// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Combine common code into functions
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
// V3Combine's Transformations:
//
//      Combine identical CFuncs by retaining only a single copy
//      Also drop empty CFuncs
//
//      Also combine CFuncs that differ only in the variables they reference
//      outside their instance. Such a reference then goes through an indirect
//      member variable. An AstIndirect under the AstScope of each instance says
//      which variable the member points to in that instance.
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Combine.h"

#include "V3DupFinder.h"
#include "V3Stats.h"
#include "V3VNUserAllocator.h"

#include <algorithm>
#include <list>
#include <map>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

class CombineVisitor final : VNVisitor, V3DupFinderUserSame {
    // NODE STATE
    // AstNodeModule::user1()   List of AstCFuncs in this module (via m_cfuncs)
    // AstCFunc::user1()        CFuncInfo (via m_cfuncInfo)
    // *::user4()               Used by V3Hasher
    const VNUser1InUse m_user1InUse;

    // TYPES
    using funcit_t = std::list<AstCFunc*>::iterator;
    struct CFuncs final {
        std::list<AstCFunc*> m_fast;  // Functions that are not slow
        std::list<AstCFunc*> m_slow;  // Functions marked for slow files
    };
    // A variable outside the instance of the function referencing it
    struct Target final {
        AstVar* m_varp;  // The variable
        VSelfPointerText m_selfPointer;  // Absolute pointer to the instance holding it
        bool operator==(const Target& other) const {
            return m_varp == other.m_varp && m_selfPointer == other.m_selfPointer;
        }
    };
    struct CFuncInfo final {
        std::vector<AstCCall*> m_callSites;  // Call sites of this function
        std::vector<AstNbaEnqueue*> m_enqueueSites;  // Enqueues of closures calling this function
        // Placeholders for outside variables, in order of first reference
        std::vector<AstVar*> m_placeholderps;
        // The target of each placeholder, in each scope the function runs in
        std::map<AstScope*, std::vector<Target>> m_targets;
        size_t m_index = 0;  // Position in the list of functions being combined
        bool m_replaced = false;  // Already replaced by an equivalent function
    };

    // STATE
    VNUser1Allocator<AstNodeModule, CFuncs> m_cfuncs;  // AstCFuncs under module
    VNUser1Allocator<AstCFunc, CFuncInfo> m_cfuncInfo;  // Data associated with each AstCFunc
    AstNodeModule* m_modp = nullptr;  // Current module
    AstCFunc* m_cfuncp = nullptr;  // Current function, if it can have placeholders
    // Placeholder of each target in the current function
    std::map<std::pair<const AstVar*, std::string>, AstVar*> m_placeholderps;
    const V3Hasher m_hasher;  // For hashing
    VDouble0 m_cfuncsCombined;  // Statistic tracking
    VDouble0 m_indirectsCreated;  // Statistic tracking
    size_t m_nIndirect = 0;  // Number of indirect variables created in the current module

    // METHODS

    void removeEmptyFunctions(std::list<AstCFunc*>& funcps) {
        for (funcit_t it = funcps.begin(), nit; it != funcps.end(); it = nit) {
            AstCFunc* const funcp = *it;
            nit = it;
            ++nit;

            if (funcp->emptyBody()) {
                // Delete call sites
                std::vector<AstCCall*>& callSites = m_cfuncInfo(funcp).m_callSites;
                for (AstCCall* const callp : callSites) {
                    UASSERT_OBJ(VN_IS(callp->backp(), StmtExpr), callp,
                                "Deleting non-statement call");
                    VL_DO_DANGLING(callp->backp()->unlinkFrBack()->deleteTree(), callp);
                }
                callSites.clear();
                // Remove from list
                funcps.erase(it);
                // Delete function
                VL_DO_DANGLING(funcp->unlinkFrBack()->deleteTree(), funcp);
            }
        }
    }

    // Equal functions can only be combined if they have the same targets in the scopes
    // they both run in
    bool isSame(AstNode* ap, AstNode* bp) override {
        const auto* aTargetsp = &m_cfuncInfo(VN_AS(ap, CFunc)).m_targets;
        const auto* bTargetsp = &m_cfuncInfo(VN_AS(bp, CFunc)).m_targets;
        if (aTargetsp->size() > bTargetsp->size()) std::swap(aTargetsp, bTargetsp);
        for (const auto& pair : *aTargetsp) {
            const auto it = bTargetsp->find(pair.first);
            if (it != bTargetsp->end() && it->second != pair.second) return false;
        }
        return true;
    }

    // Make each placeholder of a remaining function refer to its targets
    void resolvePlaceholders(AstNodeModule* modp, AstCFunc* funcp) {
        const CFuncInfo& info = m_cfuncInfo(funcp);
        std::map<const AstVar*, const Target*> directs;  // Placeholders with a single target
        for (size_t i = 0; i < info.m_placeholderps.size(); ++i) {
            AstVar* const varp = info.m_placeholderps[i];
            const Target& target = info.m_targets.begin()->second[i];
            if (std::all_of(info.m_targets.begin(), info.m_targets.end(),
                            [&](const std::pair<AstScope* const, std::vector<Target>>& pair) {
                                return pair.second[i] == target;
                            })) {
                directs.emplace(varp, &target);
                pushDeletep(varp);
                continue;
            }
            // The target differs between scopes. Make the placeholder a member pointing
            // to the target of each scope.
            varp->name("__Vindirect" + std::to_string(m_nIndirect++));
            varp->setIndirect();
            modp->addStmtsp(varp);
            FileLine* const flp = varp->fileline();
            for (const auto& pair : info.m_targets) {
                AstScope* const scopep = pair.first;
                AstVarRef* const indirectp = new AstVarRef{flp, varp, VAccess::READWRITE};
                indirectp->selfPointer(
                    VSelfPointerText{VSelfPointerText::VlSyms{}, scopep->nameDotless()});
                const Target& scopeTarget = pair.second[i];
                // Optimizations must treat it as public if any of its targets is
                if (scopeTarget.m_varp->isSigPublic()) varp->sigPublic(true);
                if (scopeTarget.m_varp->isReadByDpi()) varp->setReadByDpi();
                if (scopeTarget.m_varp->isWrittenByDpi()) varp->setWrittenByDpi();
                AstVarRef* const targetp
                    = new AstVarRef{flp, scopeTarget.m_varp, VAccess::READWRITE};
                targetp->selfPointer(scopeTarget.m_selfPointer);
                scopep->addBlocksp(new AstIndirect{flp, indirectp, targetp});
            }
        }
        if (directs.empty()) return;
        funcp->foreach([&](AstVarRef* refp) {
            const auto it = directs.find(refp->varp());
            if (it == directs.end()) return;
            refp->varp(it->second->m_varp);
            refp->selfPointer(it->second->m_selfPointer);
        });
    }

    // One pass of combining. Returns true if did replacement.
    bool combinePass(std::list<AstCFunc*>& funcps, V3DupFinder& dupFinder) {
        bool replaced = false;

        // Replace all identical functions with the first function in the list
        for (funcit_t it = funcps.begin(), nit; it != funcps.end(); it = nit) {
            AstCFunc* const funcp = *it;
            nit = it;
            ++nit;

            // Remove functions already replaced in the previous iteration
            if (m_cfuncInfo(funcp).m_replaced) {
                funcps.erase(it);
                VL_DO_DANGLING(pushDeletep(funcp->unlinkFrBack()), funcp);
                continue;
            }

            while (true) {
                auto dit = dupFinder.findDuplicate(funcp, this);
                if (dit == dupFinder.end()) break;

                AstCFunc* oldp = VN_AS(dit->second, CFunc);
                AstCFunc* newp = funcp;
                UASSERT_OBJ(!m_cfuncInfo(oldp).m_replaced, oldp,
                            "Should have been removed from dupFinder");

                // Swap them, if the duplicate is earlier in the list of functions. This is
                // necessary because replacing a call site in a later function might have made that
                // function equivalent to an earlier function, but we want the first equivalent
                // function in the list to be the canonical one.
                if (m_cfuncInfo(oldp).m_index < m_cfuncInfo(newp).m_index) {
                    std::swap(oldp, newp);
                }

                // Something is being replaced
                UINFO(9, "Replacing " << oldp);
                UINFO(9, "     with " << newp);
                ++m_cfuncsCombined;
                replaced = true;

                // Mark as replaced
                CFuncInfo& oldInfo = m_cfuncInfo(oldp);
                oldInfo.m_replaced = true;
                // The replacement now also runs in the scopes of the replaced function
                m_cfuncInfo(newp).m_targets.insert(oldInfo.m_targets.begin(),
                                                   oldInfo.m_targets.end());
                for (AstVar* const varp : oldInfo.m_placeholderps) pushDeletep(varp);

                // Redirect the calls
                for (AstCCall* const callp : m_cfuncInfo(oldp).m_callSites) {
                    // For sanity check only
                    const V3Hash oldHash = m_hasher(callp);

                    // Redirect the call
                    callp->funcp(newp);

                    // When redirecting a call to an equivalent function, we do not need to re-hash
                    // the caller, because the hash of the two calls must be the same, and hence
                    // the hash of the caller should not change.
                    UASSERT_OBJ(oldHash == m_hasher.rehash(callp), callp, "Hash changed");
                }
                // Redirect the enqueued closures, likewise
                for (AstNbaEnqueue* const enqueuep : m_cfuncInfo(oldp).m_enqueueSites) {
                    // For sanity check only
                    const V3Hash oldHash = m_hasher(enqueuep);
                    enqueuep->funcp(newp);
                    UASSERT_OBJ(oldHash == m_hasher.rehash(enqueuep), enqueuep, "Hash changed");
                }

                // Erase the replaced duplicate
                UASSERT_OBJ(dupFinder.erase(oldp) == 1, oldp, "Replaced node not in dupFinder");

                // If we just replaced the function we are iterating (because there was an
                // equivalent earlier in the list), then move on, as this is on longer a candidate
                if (oldp == funcp) break;
            }
        }

        return replaced;
    }

    // cppcheck-suppress constParameterPointer
    void process(AstNetlist* netlistp) {
        // First, remove empty functions. We need to do this separately, because removing
        // calls can change the hashes of the callers.
        for (AstNodeModule* const modulep : netlistp->modulespList()) {
            removeEmptyFunctions(m_cfuncs(modulep).m_fast);
            removeEmptyFunctions(m_cfuncs(modulep).m_slow);
        }

        // Combine functions within each module
        for (AstNodeModule* const modulep : netlistp->modulespList()) {
            VL_RESTORER(m_nIndirect);
            // Put fast functions first, so they are preferred over slow functions
            auto funcps = std::move(m_cfuncs(modulep).m_fast);
            funcps.splice(funcps.end(), m_cfuncs(modulep).m_slow);

            V3DupFinder dupFinder{m_hasher};

            // First, hash all functions, and record their position in the list
            size_t index = 0;
            for (AstCFunc* const funcp : funcps) {
                m_cfuncInfo(funcp).m_index = index++;
                dupFinder.insert(funcp);
            }

            // Iterate to fixed point
            while (combinePass(funcps, dupFinder)) {}

            for (AstCFunc* const funcp : funcps) resolvePlaceholders(modulep, funcp);
            m_indirectsCreated += m_nIndirect;
        }
    }

    // VISITORS
    void visit(AstNetlist* nodep) override {
        // Gather functions and references
        iterateChildrenConst(nodep);
        // Combine functions
        process(nodep);
    }
    void visit(AstNodeModule* nodep) override {
        UASSERT_OBJ(!m_modp, nodep, "Should not nest");
        VL_RESTORER(m_modp);
        m_modp = nodep;
        iterateChildrenConst(nodep);
    }
    void visit(AstCFunc* nodep) override {
        VL_RESTORER(m_cfuncp);
        VL_RESTORER_CLEAR(m_placeholderps);
        // Placeholders need the scope the function runs in, and 'this' to reach indirect variables
        if (!nodep->dontCombine() && nodep->scopep() && !nodep->isStatic()) m_cfuncp = nodep;
        iterateChildrenConst(nodep);
        if (nodep->dontCombine()) return;
        auto& coll = nodep->slow() ? m_cfuncs(m_modp).m_slow : m_cfuncs(m_modp).m_fast;
        coll.emplace_back(nodep);
    }
    void visit(AstVarRef* nodep) override {
        // Replace references to external (hierarchical) instance variables with placeholders.
        // Functions that differ only in these targets then compare equal. Placeholders are
        // numbered in order of first reference. Equal functions then also agree on which
        // references share a target.

        // Only in compatible functions
        if (!m_cfuncp) return;
        // Only for hierarchical references
        if (!nodep->selfPointer().isVlSym()) return;
        // An interface reference is emitted as the address of the instance
        if (nodep->varp()->isIfaceRef()) return;

        AstVar*& placeholderpr = m_placeholderps[{nodep->varp(), nodep->selfPointer().asString()}];
        if (!placeholderpr) {
            CFuncInfo& info = m_cfuncInfo(m_cfuncp);
            const std::string name = "__Vindirect" + std::to_string(info.m_placeholderps.size());
            placeholderpr
                = new AstVar{nodep->fileline(), VVarType::MODULETEMP, name, nodep->varp()};
            info.m_placeholderps.push_back(placeholderpr);
            info.m_targets[m_cfuncp->scopep()].push_back({nodep->varp(), nodep->selfPointer()});
        }
        nodep->varp(placeholderpr);
        nodep->selfPointer(VSelfPointerText{VSelfPointerText::This{}});
    }
    void visit(AstCCall* nodep) override {
        iterateChildrenConst(nodep);
        AstCFunc* const funcp = nodep->funcp();
        if (funcp->dontCombine()) return;
        m_cfuncInfo(funcp).m_callSites.emplace_back(nodep);
    }
    void visit(AstNbaEnqueue* nodep) override {
        iterateChildrenConst(nodep);
        m_cfuncInfo(nodep->funcp()).m_enqueueSites.emplace_back(nodep);
    }

    void visit(AstAddrOfCFunc* nodep) override {
        iterateChildrenConst(nodep);
        if (nodep->funcp()->dontCombine()) return;
        // LCOV_EXCL_START
        // We cannot yet handle references via AstAddrOfCFunc, but currently those are
        // only taken of DPI import prototypes, which are not combined, and created by
        // V3ExecGraph, which runs later. Blow up in case this changes.
        nodep->v3fatalSrc(
            "Don't know how to combine functions that are referenced via AstAddrOfCFunc");
        // LCOV_EXCL_STOP
    }

    //--------------------
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

    // CONSTRUCTORS
    explicit CombineVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~CombineVisitor() override {
        V3Stats::addStat("Optimizations, Combine, CFuncs combined", m_cfuncsCombined);
        V3Stats::addStat("Optimizations, Combine, indirect vars created", m_indirectsCreated);
    }

public:
    static void apply(AstNetlist* netlistp) { CombineVisitor{netlistp}; }
};

//######################################################################
// Combine class functions

void V3Combine::combineAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    CombineVisitor::apply(nodep);
    V3Global::dumpCheckGlobalTree("combine", 0, dumpTreeEitherLevel() >= 3);
}
