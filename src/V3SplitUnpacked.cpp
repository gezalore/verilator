// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Split unpacked arrays and structs into separate variables
//
// Code available from: https://verilator.org
//
//*************************************************************************
//
// This program is free software; you can redistribute it and/or modify it
// under the terms of either the GNU Lesser General Public License Version 3
// or the Perl Artistic License Version 2.0.
// SPDX-FileCopyrightText: 2003-2026 Wilson Snyder
// SPDX-License-Identifier: LGPL-3.0-only OR Artistic-2.0
//
//*************************************************************************
// V3SplitUnpacked replaces variables of unpacked array or unpacked struct
// type with one variable per element/member (component). This avoids UNOPTFLAT
// and enables further optimization of the individual components.
//
// A variable is split unless it is of a kind that cannot be split (primary IO,
// public, forceable, etc.), or it is referenced other than in these candidate
// constructs:
//   - ARRAYSEL(VARREF, CONST)
//   - STRUCTSEL(VARREF)
//   - the whole LHS of an assignment, where the RHS is:
//     - a select path, with constant or variable indices (e.g. 'a = b[i].c')
//     - a pure CONSPACKUORSTRUCT or INITARRAY independent of the variable
//     - a CRESET
//   - the whole RHS of an assignment, where the LHS is:
//     - a select path, with constant or variable indices (e.g. 'b[i].c = a')
//
// A traversal records the candidates, and marks variables referenced in any
// other way as unsupported. Then the candidates are split in rounds. Selects
// are replaced with references to the components. Assignments are expanded
// component-wise, selecting the components from a side that is not split.
// Replacing a select can make its parent a candidate, which is recorded for the
// next round, or reveal an unsupported use of the component, which is marked.
// All references to a component are created in the round its parent is split,
// and its candidates are only split in the next round, so a component is always
// marked before any of its candidates are split. An assignment containing
// selects still pending is postponed until they are split, as expanding it
// would delete them.
//
// The component AstVars are shared between all scopes of the original AstVar,
// each split AstVarScope gets its own component AstVarScopes. If the original
// is traced, it is kept and driven from the components, so the trace is
// unchanged. Other originals are left unreferenced, for V3Dead to remove.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3SplitUnpacked.h"

#include "V3AstUserAllocator.h"
#include "V3MemberMap.h"
#include "V3Stats.h"

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################

class SplitUnpackedVisitor final : public VNVisitor {
    // NODE STATE
    //  AstVar::user1()             -> Split elements, via m_splitVarps
    //  AstVarScope::user1()        -> Split elements, via m_splitVscps
    //  AstStructDType::user1()     -> Members, via m_members
    //  AstMemberDType::user1()     -> uint64_t: index of the member, set by members()
    //  AstVar::user2()             -> int: bit 0: supported, bit 1: evaluated (isSupported)
    //  AstVarScope::user2()        -> bool: marked as unsupported
    //  Candidate nodes::user2()    -> int: 1: recorded, pending, 2: processed or skipped
    //  AstVarScope::user3p()       -> AstVarScope*, variable this was split from
    //  AstVar::user3p()            -> AstVar*, variable this was split from
    //  AstVar::user4()             -> bool: warned that it will not be split
    const VNUser1InUse m_user1InUse;
    const VNUser2InUse m_user2InUse;
    const VNUser3InUse m_user3InUse;
    const VNUser4InUse m_user4InUse;
    AstUser1Allocator<AstVar, std::vector<AstVar*>> m_splitVarps;
    AstUser1Allocator<AstVarScope, std::vector<AstVarScope*>> m_splitVscps;
    AstUser1Allocator<AstStructDType, std::vector<AstMemberDType*>> m_members;

    // STATE
    std::vector<AstNode*> m_candidates;  // Constructs that can be split
    VMemberMap m_memberMap;  // Struct members by name

    VDouble0 m_statSplit;  // Original AstVars split

    // METHODS

    // Unpacked array or unpacked struct
    static bool isUnpacked(const AstNodeDType* dtypep) {
        dtypep = dtypep->skipRefp();
        if (VN_IS(dtypep, UnpackArrayDType)) return true;
        const AstStructDType* const structp = VN_CAST(dtypep, StructDType);
        return structp && !structp->packed();
    }

    // Reason why the kind of the variable prevents splitting, nullptr if it does not
    static const char* cannotSplitKindReason(const AstVar* varp) {
        if (!varp->isSignal() && !varp->isTemp()) return "it is not a regular signal or temporary";
        if (varp->isConst()) return "it is a constant";
        if (varp->isPrimaryIO()) return "it is a primary input or output";
        if (varp->isFuncLocal() && varp->isIO()) return "it is a function argument";
        if (varp->isRef()) return "it is a ref port";
        if (varp->isSigPublic()) return "it is public";
        if (varp->isForced()) return "it is forceable";
        if (varp->isReadByDpi()) return "it is read via DPI";
        if (varp->isWrittenByDpi()) return "it is written via DPI";
        if (varp->delayp()) return "it has a net delay";
        return nullptr;
    }

    // Warn if splitting was requested via split_var, cannot be done for reasonp
    void warnNoSplit(AstVar* varp, const AstNode* wherep, const char* reasonp) {
        // Only warn if user requested splitting
        if (!varp->attrSplitVar()) return;
        // Not on components, the variable has been split already, maybe as requested
        if (varp->user3p()) return;
        // Only once per variable
        if (varp->user4SetOnce()) return;
        wherep->v3warn(SPLITVAR, varp->prettyNameQ()
                                     << " marked split_var but will not be split because "
                                     << reasonp << ".\n");
    }

    // Is the variable supported by this pass. Its eligibility is evaluated on first use, so
    // it is known even if a reference is visited before the AstVar itself.
    bool isSupported(AstVar* varp) {
        if (varp->user2()) return varp->user2() & 1;
        const bool supported = [&]() {
            // Not the job of this pass to split
            if (!isUnpacked(varp->dtypep())) return false;
            // This pass should split, warn that it cannot be split
            if (const char* const reasonp = cannotSplitKindReason(varp)) {
                warnNoSplit(varp, varp, reasonp);
                return false;
            }
            return true;
        }();
        varp->user2(2 | supported);
        return supported;
    }

    // Is this reference to a supported variable. When called during the traversal it might
    // return true for a reference that is only found to be used in an unsupported way later.
    bool isSupported(const AstVarRef* nodep) {
        if (!nodep) return false;
        const AstVarScope* const vscp = nodep->varScopep();
        return isSupported(vscp->varp()) && !vscp->user2();
    }

    // Members of a struct type in declaration order, so indexable by integers
    const std::vector<AstMemberDType*>& members(AstStructDType* dtypep) {
        std::vector<AstMemberDType*>& membersr = m_members(dtypep);
        if (membersr.empty()) {
            for (AstNode* mp = dtypep->membersp(); mp; mp = mp->nextp()) {
                mp->user1(static_cast<uint64_t>(membersr.size()));
                membersr.push_back(VN_AS(mp, MemberDType));
            }
        }
        return membersr;
    }

    // Index of the member of a struct type with the given name
    size_t memberIndex(AstStructDType* dtypep, const std::string& name) {
        members(dtypep);  // Assigns the indices
        const AstNode* const memberp = m_memberMap.findMember(dtypep, name);
        UASSERT_OBJ(memberp, dtypep, "Struct member not found: " << name);
        return static_cast<size_t>(memberp->user1());
    }

    // Number of components (elements or members) of a splittable type
    size_t numComponents(AstNodeDType* dtypep) {
        dtypep = dtypep->skipRefp();
        if (const AstUnpackArrayDType* const arrayp = VN_CAST(dtypep, UnpackArrayDType)) {
            return arrayp->elementsConst();
        }
        return members(VN_AS(dtypep, StructDType)).size();
    }

    // Value of element 'idx' if 'nodep' is an array or struct cons, nullptr otherwise
    AstNodeExpr* consElemp(AstNodeExpr* nodep, size_t idx) {
        if (const AstInitArray* const initp = VN_CAST(nodep, InitArray)) {
            return initp->getIndexDefaultedValuep(idx);
        }
        if (const AstConsPackUOrStruct* const consp = VN_CAST(nodep, ConsPackUOrStruct)) {
            AstNodeDType* const dtypep = consp->dtypep()->skipRefp();
            const AstMemberDType* const memberp = members(VN_AS(dtypep, StructDType)).at(idx);
            for (AstConsPackMember* mp = consp->membersp(); mp;
                 mp = VN_AS(mp->nextp(), ConsPackMember)) {
                if (mp->dtypep() == memberp) return mp->rhsp();
            }
        }
        return nullptr;
    }

    // Select path rooted at a variable reference, so can be cloned and selected from. Indices
    // must be constants or variable references: these are read again by each expanded
    // assignment, but are scalars, so cannot be written by them.
    static bool isPath(const AstNodeExpr* nodep) {
        // Not rooted at a forced variable, the expanded assignments would access it by element
        // or member, which trips several bugs in V3Force
        if (const AstVarRef* const refp = VN_CAST(nodep, VarRef)) return !refp->varp()->isForced();
        if (const AstArraySel* const selp = VN_CAST(nodep, ArraySel)) {
            const AstNodeExpr* const bitp = selp->bitp();
            if (!VN_IS(bitp, Const) && !VN_IS(bitp, VarRef)) return false;
            return isPath(selp->fromp());
        }
        if (const AstStructSel* const selp = VN_CAST(nodep, StructSel)) {
            return isPath(selp->fromp());
        }
        return false;
    }

    // Components correspond one to one, at all levels
    static bool isSameShape(const AstNodeDType* ap, const AstNodeDType* bp) {
        ap = ap->skipRefp();
        bp = bp->skipRefp();
        const AstUnpackArrayDType* const aArrayp = VN_CAST(ap, UnpackArrayDType);
        const AstUnpackArrayDType* const bArrayp = VN_CAST(bp, UnpackArrayDType);
        if (!aArrayp || !bArrayp) return ap == bp;
        UASSERT_OBJ(aArrayp->elementsConst() == bArrayp->elementsConst(), ap,
                    "Assignment between arrays of different size");
        if (aArrayp->declRange().ascending() != bArrayp->declRange().ascending()) return false;
        if (!isUnpacked(aArrayp->subDTypep())) return true;
        return isSameShape(aArrayp->subDTypep(), bArrayp->subDTypep());
    }

    // Array or struct cons with pure component values that do not read 'vscp'. The values are
    // cloned into the expanded assignments, which are not simultaneous, so must not read the
    // variable written by them.
    bool isIndependentCons(AstNodeExpr* nodep, const AstVarScope* vscp) {
        if (!VN_IS(nodep, InitArray) && !VN_IS(nodep, ConsPackUOrStruct)) return false;
        for (size_t i = 0; i < numComponents(nodep->dtypep()); ++i) {
            AstNodeExpr* const valuep = consElemp(nodep, i);
            if (!valuep || !valuep->isPure()) return false;
            const bool readsVar = valuep->exists([&](const AstVarRef* refp) {  //
                return refp->varScopep() == vscp;
            });
            if (readsVar) return false;
        }
        return true;
    }

    // Record candidate, unless already recorded
    void recordCandidate(AstNode* nodep) {
        if (nodep->user2()) return;
        nodep->user2(1);  // Pending
        m_candidates.push_back(nodep);
    }

    // Traced, so must be kept, and driven from the components
    static bool isKept(const AstVarScope* vscp) {
        if (vscp->user3p()) return isKept(VN_AS(vscp->user3p(), VarScope));
        const AstVar* const varp = vscp->varp();
        return varp->isTrace() && vscp->isTrace();
    }

    // Create a new AstVar for an component of 'varp'
    AstVar* newComponent(AstVar* varp, const std::string& suffix, AstNodeDType* dtypep) {
        const std::string name = varp->name() + suffix;
        AstVar* const newp = new AstVar{varp->fileline(), varp->varType(), name, dtypep};
        newp->lifetime(varp->lifetime());
        newp->funcLocal(varp->isFuncLocal());
        newp->isStatic(varp->isStatic());
        newp->noReset(varp->noReset());
        newp->hasUserInit(varp->hasUserInit());
        newp->propagateAttrFrom(varp);
        newp->direction(varp->direction());
        newp->attrSplitVar(varp->attrSplitVar());
        newp->user3p(varp);
        return newp;
    }

    // Select element 'idx' of 'fromp', which must be of splittable type
    AstNodeExpr* newSel(AstNodeExpr* fromp, size_t idx) {
        FileLine* const flp = fromp->fileline();
        // If unpacked array, it's an ArraySel
        AstNodeDType* const dtypep = fromp->dtypep()->skipRefp();
        if (VN_IS(dtypep, UnpackArrayDType)) {
            return new AstArraySel{flp, fromp, static_cast<int>(idx)};
        }
        // Otherwise must be an unpacked struct, so a StructSel
        const AstMemberDType* const memberp = members(VN_AS(dtypep, StructDType)).at(idx);
        AstStructSel* const selp = new AstStructSel{flp, fromp, memberp->name()};
        selp->dtypep(memberp->subDTypep());
        return selp;
    }

    // Get the split components of the given AstVar, create them if needed
    const std::vector<AstVar*>& components(AstVar* varp) {
        std::vector<AstVar*>& elempsr = m_splitVarps(varp);
        if (!elempsr.empty()) return elempsr;

        // Splitting this variable, record stats, unless a component split further
        if (!varp->user3p()) ++m_statSplit;

        // Create the split AstVars when first requested
        AstNodeDType* const dtypep = varp->dtypep()->skipRefp();
        AstVar* newsp = nullptr;
        if (const AstUnpackArrayDType* const arrayp = VN_CAST(dtypep, UnpackArrayDType)) {
            AstNodeDType* const cdtypep = arrayp->subDTypep();
            for (int i : arrayp->declRange().seqLoToHi()) {
                const std::string idx = AstNode::encodeNumber(i);
                AstVar* const newp = newComponent(varp, "__BRA__" + idx + "__KET__", cdtypep);
                elempsr.push_back(newp);
                newsp = AstNode::addNext(newsp, newp);
            }
        } else {
            for (AstMemberDType* const memberp : members(VN_AS(dtypep, StructDType))) {
                AstNodeDType* const cdtypep = memberp->subDTypep();
                AstVar* const newp = newComponent(varp, "__DOT__" + memberp->name(), cdtypep);
                elempsr.push_back(newp);
                newsp = AstNode::addNext(newsp, newp);
            }
        }
        varp->addNextHere(newsp);

        // Return the indexable vector
        return elempsr;
    }

    // Get the split components of the given AstVarScope, create them if needed
    const std::vector<AstVarScope*>& components(AstVarScope* vscp) {
        std::vector<AstVarScope*>& elempsr = m_splitVscps(vscp);
        if (!elempsr.empty()) return elempsr;

        // Create the split AstVarScopes when first requested
        const std::vector<AstVar*>& varps = components(vscp->varp());
        AstScope* const scopep = vscp->scopep();
        AstVarScope* newsp = nullptr;
        for (AstVar* const varp : varps) {
            AstVarScope* const newp = new AstVarScope{vscp->fileline(), scopep, varp};
            newp->user3p(vscp);
            elempsr.push_back(newp);
            newsp = AstNode::addNext(newsp, newp);
        }
        vscp->addNextHere(newsp);

        // If the original is kept (maybe after repeated splitting), drive it from the components
        if (isKept(vscp)) {
            FileLine* const flp = vscp->fileline();
            for (size_t i = 0; i < elempsr.size(); ++i) {
                AstNodeExpr* const rhsp = new AstVarRef{flp, elempsr[i], VAccess::READ};
                AstNodeExpr* const lhsp = newSel(new AstVarRef{flp, vscp, VAccess::WRITE}, i);
                scopep->addBlocksp(new AstAlways{new AstAssignW{flp, lhsp, rhsp}});
            }
        }

        // Return the indexable vector
        return elempsr;
    }

    // Get the 'idx' component of the split expression 'nodep'
    AstNodeExpr* newSplit(AstNodeExpr* nodep, size_t idx) {
        const AstVarRef* const refp = VN_CAST(nodep, VarRef);
        if (isSupported(refp)) {
            AstVarScope* const vscp = components(refp->varScopep())[idx];
            return new AstVarRef{refp->fileline(), vscp, refp->access()};
        }
        // A select path not being split, select the component from it
        return newSel(nodep->cloneTree(false), idx);
    }

    // Split the candidate, if still possible: a variable might have been marked as
    // unsupported since the candidate was recorded due to other references. Returns the
    // replacement, or nullptr if not split.
    AstVarRef* split(AstArraySel* nodep) {
        AstVarRef* const fromp = VN_AS(nodep->fromp(), VarRef);
        // Needs the variable selected from to be supported
        if (!isSupported(fromp)) return nullptr;
        const size_t index = VN_AS(nodep->bitp(), Const)->toUInt();
        AstVarScope* const vscp = components(fromp->varScopep())[index];
        return new AstVarRef{nodep->fileline(), vscp, fromp->access()};
    }
    AstVarRef* split(AstStructSel* nodep) {
        AstVarRef* const fromp = VN_AS(nodep->fromp(), VarRef);
        // Needs the variable selected from to be supported
        if (!isSupported(fromp)) return nullptr;
        AstStructDType* const dtypep = VN_AS(fromp->dtypep()->skipRefp(), StructDType);
        const size_t index = memberIndex(dtypep, nodep->name());
        AstVarScope* const vscp = components(fromp->varScopep())[index];
        return new AstVarRef{nodep->fileline(), vscp, fromp->access()};
    }
    AstNodeAssign* split(AstNodeAssign* assp) {
        AstNodeExpr* const lhsp = assp->lhsp();
        AstNodeExpr* const rhsp = assp->rhsp();
        // Needs either side to be supported, the components are selected from the other
        if (!isSupported(VN_CAST(lhsp, VarRef)) && !isSupported(VN_CAST(rhsp, VarRef))) {
            return nullptr;
        }
        AstNodeAssign* newsp = nullptr;
        const size_t nComponents = numComponents(lhsp->dtypep());
        for (size_t i = 0; i < nComponents; ++i) {
            AstNodeExpr* const newLhsp = newSplit(lhsp, i);
            AstNodeExpr* const newRhsp = [&]() -> AstNodeExpr* {
                if (const AstCReset* const cresetp = VN_CAST(rhsp, CReset)) {
                    // Only allowed if the LHS is being split, so the LHS is a VarRef
                    AstVar* const varp = VN_AS(newLhsp, VarRef)->varp();
                    return new AstCReset{cresetp->fileline(), varp, false};
                }
                if (AstNodeExpr* const valuep = consElemp(rhsp, i)) {
                    return valuep->cloneTreePure(false);
                }
                return newSplit(rhsp, i);
            }();
            newsp = AstNode::addNext(newsp, assp->cloneType(newLhsp, newRhsp));
        }
        return newsp;
    }
    AstNode* split(AstNode* nodep) {
        if (AstArraySel* const selp = VN_CAST(nodep, ArraySel)) return split(selp);
        if (AstStructSel* const selp = VN_CAST(nodep, StructSel)) return split(selp);
        return split(VN_AS(nodep, NodeAssign));
    }

    // Split the current candidates. Splitting can reveal new candidates, which are recorded for
    // the next round.
    void splitRound() {
        // Take current candidates, will add new ones as we go after splitting
        std::vector<AstNode*> candidates;
        candidates.swap(m_candidates);
        // Split each candidate
        for (AstNode* const nodep : candidates) {
            // Expanding an assignment deletes the selects in it, so if it contains
            // selects still pending, postpone it until they are split
            if (AstNodeAssign* const assp = VN_CAST(nodep, NodeAssign)) {
                const bool hasPending = assp->exists([](const AstNodeExpr* np) {
                    return (VN_IS(np, ArraySel) || VN_IS(np, StructSel)) && np->user2() == 1;
                });
                if (hasPending) {
                    m_candidates.push_back(assp);
                    continue;
                }
            }

            // Split it, if still possible
            AstNode* const newp = split(nodep);
            if (!newp) {
                nodep->user2(2);  // Skipped
                continue;
            }

            // Replace the candidate with the new split node
            nodep->replaceWith(newp);
            VL_DO_DANGLING(pushDeletep(nodep), nodep);

            // Record/mark for the next round. A replaced select is a single reference, so
            // visit its new context, the parent, unless it is a packed leaf with nothing
            // more to split. Revisiting the parent records nothing twice. Expanded
            // assignments are the new contexts themselves, so are visited.
            if (AstVarRef* const refp = VN_CAST(newp, VarRef)) {
                if (isUnpacked(newp->dtypep())) {
                    if (AstNode* const parentp = refp->firstAbovep()) {
                        iterateConst(parentp);
                    } else {
                        refp->varScopep()->user2(true);  // Mark as unsupported
                    }
                }
            } else {
                iterateAndNextConstNull(newp);
            }
        }
    }

    // VISITORS - variables
    void visit(AstVar* nodep) override {
        iterateChildrenConst(nodep);
        // Evaluate eligibility, so unreferenced variables are also warned about
        isSupported(nodep);
    }

    // VISITORS - potentially splittable constructs
    void visit(AstArraySel* nodep) override {
        // Record candidate, with constant index, from a supported variable
        if (VN_IS(nodep->bitp(), Const) && isSupported(VN_CAST(nodep->fromp(), VarRef))) {
            recordCandidate(nodep);
            return;
        }
        // Otherwise descend to record or mark non splittable
        iterateChildrenConst(nodep);
    }
    void visit(AstStructSel* nodep) override {
        // Record candidate, from a supported variable
        if (isSupported(VN_CAST(nodep->fromp(), VarRef))) {
            recordCandidate(nodep);
            return;
        }
        // Otherwise descend to record or mark non splittable
        iterateChildrenConst(nodep);
    }
    void visit(AstNodeAssign* nodep) override {
        AstNodeExpr* const lhsp = nodep->lhsp();
        AstNodeExpr* const rhsp = nodep->rhsp();

        // Check the assignment itself first
        if ((!VN_IS(nodep, Assign)  // Only Assign
             && !VN_IS(nodep, AssignW)  // or AssignW
             && !VN_IS(nodep, AssignDly)  // or AssignDly
             )
            || nodep->timingControlp()  // without timing control
            || !isUnpacked(lhsp->dtypep())  // of unpacked type
            || !isSameShape(lhsp->dtypep(), rhsp->dtypep())  // with corresponding components
        ) {
            iterateChildrenConst(nodep);
            return;
        }

        // Check the LHS and RHS
        const bool lSup = isSupported(VN_CAST(lhsp, VarRef));
        const bool rSup = isSupported(VN_CAST(rhsp, VarRef));

        // Both sides are splittable references
        if (lSup && rSup) {
            recordCandidate(nodep);
            return;
        }

        // The LHS is a splittable reference, the RHS must be a splittable expression
        if (lSup) {
            // Reset, select path, or cons not reading the LHS variable
            if (VN_IS(rhsp, CReset)  //
                || isPath(rhsp)  //
                || isIndependentCons(rhsp, VN_AS(lhsp, VarRef)->varScopep())) {
                iterateConst(rhsp);  // Still need to gather candidates in it
                recordCandidate(nodep);
                return;
            }
        }

        // The RHS is a splittable reference, the LHS must be a splittable expression
        if (rSup) {
            // Select path
            if (isPath(lhsp)) {
                iterateConst(lhsp);  // Still need to gather candidates in it
                recordCandidate(nodep);
                return;
            }
        }

        // Otherwise descend to record or mark non splittable
        iterateChildrenConst(nodep);
    }

    // VISITORS - non splittable constructs
    void visit(AstVarRef* nodep) override {
        // A reference not explicitly found in the splittable constructs is not splittable
        AstVarScope* const vscp = nodep->varScopep();
        AstVar* const varp = vscp->varp();
        // Nothing to do if the variable cannot be split anyway, already warned if needed
        if (!isSupported(varp)) return;
        vscp->user2(true);
        warnNoSplit(varp, nodep, "it is referenced in an unsupported way");
    }
    void visit(AstMemberSel* nodep) override {
        iterateChildrenConst(nodep);
        AstVar* const varp = nodep->varp();
        // Nothing to do if the variable cannot be split anyway, already warned if needed
        if (!isSupported(varp)) return;
        varp->user2(2);  // Evaluated, not supported
        warnNoSplit(varp, nodep, "it is accessed indirectly");
    }

    // VISITORS - descent
    void visit(AstNodeDType*) override {}  // No references in data types
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

    // CONSTRUCTORS
    explicit SplitUnpackedVisitor(AstNetlist* netlistp) {
        // Gather AstVarScopes that might be split, and their references
        iterateConst(netlistp);

        // Split them, in rounds, until no candidates remain
        while (!m_candidates.empty()) splitRound();

        V3Stats::addStat("Optimizations, SplitUnpacked, variables split", m_statSplit);
    }

public:
    static void apply(AstNetlist* netlistp) { SplitUnpackedVisitor{netlistp}; }
};

//######################################################################
// V3SplitUnpacked class functions

void V3SplitUnpacked::splitUnpackedAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    SplitUnpackedVisitor::apply(nodep);
    V3Global::dumpCheckGlobalTree("split_unpacked", 0, dumpTreeEitherLevel() >= 3);
}
