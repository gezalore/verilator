// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Add temporaries, such as for delayed nodes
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
// V3Delayed's Transformations:
//
// Convert AstAssignDly into temporaries an specially scheduled blocks.
// For the Pre/Post scheduling semantics, see V3OrderGraph.
//
// There are several "Schemes" we can choose from for implementing a
// non-blocking assignment (NBA), represented by an AstAssignDly.
//
// It is assumed and required in this pass that each NBA updates at
// most one variable. Earlier passes should have ensured this.
//
// Each variable is associated with a single NBA scheme, that is, all
// NBAs targeting the same variable will use the scheme assigned to
// that variable. This necessitates a global analysis of all NBAs
// before any decision can be made on how to handle them.
//
// The algorithm proceeds in 3 steps.
// 1. Gather all AstAssignDly non-blocking assignments (NBAs) in the
//    whole design. Note usage context of variables updated by these NBAs.
//    This is implemented in the 'visit' methods
// 2. For each variable that is the target of an NBA, decide which of
//    the possible conversion schemes to use, based on info gathered in
//    step 1.
//    This is implemented in the 'chooseScheme' method
// 3. For each NBA gathered in step 1, convert it based on the scheme
//    selected in step 2.
//    This is implemented in the 'prepare*'/'convert*' methods. The
//    'prepare*' methods do the parts common for all NBAs updating
//    the given variable. The 'convert*' methods then convert each
//    AstAssignDly separately
//
// These are the possible NBA Schemes:
// "Shadow variable" scheme. Used for non-unpackedarray target
// variables in synthesizeable code. E.g.:
//   LHS <= RHS;
// is converted to:
//  - Add new "Pre-scheduled" logic:
//      __Vdly__LHS = LHS;
//  - In the original logic, replace the target variable 'LHS' with '__Vdly__LHS' variables:
//      __Vdly__LHS = RHS;
//  - Add new "Post-scheduled" logic:
//      LHS = __Vdly__LHS;
//
// "Shared flag" scheme. Used for unpacked array target variables
// in synthesizeable code. E.g.:
//   LHS[idxa][idxb] <= RHS
// is converted to:
//  - Add new "Pre-scheduled" logic:
//      __Vdly_Set__LHS = 0;
//  - In the original logic, replace the AstAssignDelay with:
//      __Vdly_Set__LHS = 1;
//      __Vdly_Dim0__LHS = idxa;
//      __Vdly_Dim1__LHS = idxb;
//      __Vdly_Val__LHS = RHS;
//  - Add new "Post-scheduled" logic:
//      if (__Vdly_Set__LHS) a[__Vdly_Dim0__LHS][__Vdly_Dim1__LHS] = __Vdly_Val__LHS;
// Multiple consecutive NBAs of compatible form can share the same  __Vdly_Set* flag
//
// "Shadow variable masked" scheme. Used for packed target variables that
// have both blocking and non-blocking updates. E.g.:
//   LHS[Index] <= RHS;
//   When there is also LHS[SomeNonOverlappingIndex] = RHS2;
// is converted to:
//  - In the original logic, replace the AstAssignDelay with:
//      __Vdly__LHS[Index] = RHS;
//      __Vdly_Mask__LHS[Index] = '1;
//  - Add new "Post-scheduled" logic:
//      LHS = (__Vdly__LHS & __Vdly_Mask__LHS) | (LHS & ~__Vdly_Mask__LHS);
//      __Vdly_Mask__LHS = '0;
//
// "Unique flag" scheme. Used without --timing for all variables updated by
// NBAs in initial blocks. E.g.:
//   LHS <= RHS;
// is converted to:
//  - In the original logic, replace the AstAssignDelay with:
//      __Vdly_SetUnique__LHS = 1;
//      __Vdly_Val__LHS = RHS;
//  - Add new "Post-scheduled" logic:
//      if (__Vdly_SetUnique__LHS) {
//         __Vdly_SetUnique__LHS = 0;
//         LHS = __Vdly_Val__LHS;
//      }
//
// The "Value Queue Whole/Partial" schemes are used for cases where the
// target of an assignment cannot be statically determined, for example,
// with an array LHS in a loop:
//   LHS[idxa][idxb] <= RHS
// is converted to:
//  - In the original logic, replace the AstAssignDelay with:
//      __Vdly_Dim0__LHS = idxa;
//      __Vdly_Dim1__LHS = idxb;
//      __Vdly_Val__LHS = RHS;
//      __Vdly_CommitQueue__LHS.enqueue(__Vdly_Val__LHS, __Vdly_Dim0__LHS, __Vdly_Dim1__LHS);
//  - Add new "Post-scheduled" logic:
//      __Vdly_CommitQueue__LHS.commit(LHS);
//
// "Generic" scheme. Used with --timing for all variables updated by NBAs
// in suspendable processes, forks, initial blocks or functions, for
// interface members that might also be updated through a virtual interface,
// and for unpacked arrays of compound elements, unpacked structs and unions,
// and dynamically sized variables. Each update is deferred to the NBA region
// by a coroutine of its own. So is an update of a member reached through a
// handle, or of a non-static class property, as which variable in a scope it
// updates, if any, is not known statically. E.g.:
//   LHS[idxa] <= RHS
// is converted to:
//  - In the original logic, replace the AstAssignDelay with:
//      __Vdly_Dim0__LHS = idxa;
//      __Vdly_Val__LHS = RHS;
//      fork begin
//        co_await __Vnba.defer();
//        LHS[__Vdly_Dim0__LHS] = __Vdly_Val__LHS;
//      end join_none
//    The fork gets the captured values by value, so each update has its own.
//  - Add new "Post-scheduled" logic, shared by all such variables, triggered
//    with the NBAs, and when something was deferred:
//      __Vnba.commit();
//    This resumes the coroutines in the order they were deferred. V3Order
//    orders it after the clocked logic deferring in the same pass.
// An NBA with a delay awaits the commit in the time slot the delay ends in.
// The postponed region makes the delay scheduler wake then, as nothing else
// might.
//
// TODO: use the generic scheme without --timing too, as discussed in #5092
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Delayed.h"

#include "V3AstUserAllocator.h"
#include "V3ClassGraph.h"
#include "V3Const.h"
#include "V3LinkLValue.h"
#include "V3SharedTmps.h"
#include "V3Stats.h"
#include "V3UniqueNames.h"

#include <deque>
#include <map>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Convert AstAssignDlys (NBAs)

class DelayedVisitor final : public VNVisitor {
    // TYPES

    // The various NBA conversion schemes, including error cases
    enum class Scheme : uint8_t {
        Undecided = 0,
        UnsupportedCompoundArrayInLoop,
        ShadowVar,
        ShadowVarMasked,
        FlagShared,
        FlagUnique,
        ValueQueueWhole,
        ValueQueuePartial,
        Generic
    };

    // All info associated with a variable that is the target of an NBA
    class VarScopeInfo final {
    public:
        // First write reference encountered to the VarScope as the target on an NBA
        const AstVarRef* m_firstNbaRefp = nullptr;
        // Active block 'm_firstNbaRefp' is under
        const AstActive* m_fistActivep = nullptr;
        bool m_whole = false;  // Used on LHS of NBA directly via VarRef
        bool m_partial = false;  // Used on LHS of NBA under a Sel
        bool m_inLoop = false;  // Used on LHS of NBA in a loop
        // Used on LHS of NBA in suspendable process or fork, or of one with a delay
        bool m_inSuspOrFork = false;
        Scheme m_scheme = Scheme::Undecided;  // Conversion scheme to use for this variable

    private:
        // Combined sensitivities of all NBAs targeting this variable
        AstSenTree* m_senTreep = nullptr;

        // Union of stuff needed for the various schemes - use accessors below!
        union {
            struct {  // Stuff needed for Scheme::ShadowVar
                AstVarScope* vscp;  // The shadow variable
            } m_shadowVariableKit;
            struct {  // Stuff needed for Scheme::ShadowVarMasked
                AstVarScope* vscp;  // The shadow variable
                AstVarScope* maskp;  // The mask variable
            } m_shadowVarMaskedKit;
            struct {  // Stuff needed for Scheme::FlagShared
                AstActive* activep;  // The active block for the Pre/Post logic
                AstAlwaysPost* postp;  // The post block for commiting results
                AstVarScope* commitFlagp;  // The commit flag variable, for reuse
                AstIf* commitIfp;  // The previous if statement for committing, for reuse
            } m_flagSharedKit;
            struct {  // Stuff needed for Scheme::FlagUnique
                AstAlwaysPost* postp;  // The post block for commiting results
            } m_flagUniqueKit;
            struct {  // Stuff needed for Scheme::ValueQueueWhole/Scheme::ValueQueuePartial
                AstVarScope* vscp;  // The commit queue variable
            } m_valueQueueKit;
        } m_kitUnion;

    public:
        VarScopeInfo() = default;
        ~VarScopeInfo() {
            // Not linked if there was an error, or with Scheme::Generic, which copies it
            if (m_senTreep && !m_senTreep->backp()) {
                VL_DO_DANGLING(m_senTreep->deleteTree(), m_senTreep);
            }
        }
        // Accessors for the above union fields
        auto& shadowVariableKit() {
            UASSERT(m_scheme == Scheme::ShadowVar, "Inconsistent Scheme");
            return m_kitUnion.m_shadowVariableKit;
        }
        auto& shadowVarMaskedKit() {
            UASSERT(m_scheme == Scheme::ShadowVarMasked, "Inconsistent Scheme");
            return m_kitUnion.m_shadowVarMaskedKit;
        }
        auto& flagSharedKit() {
            UASSERT(m_scheme == Scheme::FlagShared, "Inconsistent Scheme");
            return m_kitUnion.m_flagSharedKit;
        }
        auto& flagUniqueKit() {
            UASSERT(m_scheme == Scheme::FlagUnique, "Inconsistent Scheme");
            return m_kitUnion.m_flagUniqueKit;
        }
        auto& valueQueueKit() {
            UASSERT(m_scheme == Scheme::ValueQueuePartial || m_scheme == Scheme::ValueQueueWhole,
                    "Inconsistent Scheme");
            return m_kitUnion.m_valueQueueKit;
        }

        // Accessor
        AstSenTree* senTreep() const { return m_senTreep; }

        // Add sensitivities
        void addSensitivity(AstSenItem* nodep) {
            if (!m_senTreep) m_senTreep = new AstSenTree{nodep->fileline(), nullptr};
            // Add a copy of each term
            m_senTreep->addSensesp(nodep->cloneTree(true));
            // Remove duplicates
            V3Const::constifyExpensiveEdit(m_senTreep);
        }
        // cppcheck-suppress constParameterPointer
        void addSensitivity(AstSenTree* nodep) { addSensitivity(nodep->sensesp()); }
    };

    // Data structure to keep track of all writes to
    struct WriteReference final {
        AstVarRef* m_refp = nullptr;  // The reference
        const AstCFunc* m_cfuncp = nullptr;  // The function the reference is in, if any
        bool m_isNBA = false;  // True if an NBA write
        bool m_inNonComb = false;  // True if reference is known to be in non-combinational logic
        WriteReference() = default;
        WriteReference(AstVarRef* refp, const AstCFunc* cfuncp, bool isNBA, bool inNonComb)
            : m_refp{refp}
            , m_cfuncp{cfuncp}
            , m_isNBA{isNBA}
            , m_inNonComb{inNonComb} {}
    };

    // Data required to lower AstAssignDelay later
    struct NBA final {
        AstAssignDly* nodep = nullptr;  // The NBA this record refers to
        AstVarScope* vscp = nullptr;  // The target variable the NBA is updating
        bool inFunc = false;  // The NBA is in a non-inlined function
    };

    // A call, to find the functions called from combinational logic, and those that may defer an
    // NBA
    struct CallSite final {
        AstNodeCCall* callp;  // The call
        const AstCFunc* callerp;  // The function the call is in, if any
        const AstActive* activep;  // The active of the process the call is in, if any
        bool inComb;  // The call is in combinational logic, if not in a function
    };

    // Where 'captureVal' keeps a value
    enum class Capture : uint8_t {
        Shared,  // In a temporary variable of the scope, shared via m_dlyTmps
        ForkByValue,  // In a temporary variable of the scope, which forks get by value
        Local  // In a local of the function, which forks get by value (V3SchedTiming)
    };

    // NODE STATE
    //  AstVar::user1()         -> bool.  Set true if already issued MULTIDRIVEN warning
    //  AstVarRef::user1()      -> bool.  Set true if target of NBA
    //  AstAssignDly::user1()   -> bool.  Set true if already visited
    //  AstAssignDly::user2p()  -> AstVarScope*: Scope this AstAssignDelay is under
    //  AstVarScope::user1p()   -> VarScopeInfo via m_vscpInfo
    //  AstVarScope::user2p()   -> AstVarRef*: First write reference to the Variable
    //  AstVarScope::user3p()   -> std::vector<WriteReference> via m_writeRefs;
    const VNUser1InUse m_user1InUse;
    const VNUser2InUse m_user2InUse;
    const VNUser3InUse m_user3InUse;

    AstUser1Allocator<AstVarScope, VarScopeInfo> m_vscpInfo;
    AstUser3Allocator<AstVarScope, std::vector<WriteReference>> m_writeRefs;

    // STATE - across all visitors
    V3SharedTmps m_dlyTmps{"__Vdly", VVarType::BLOCKTEMP};  // Temporary variables
    // Commit queue data types, by element type and partial flag. Shared by all instances,
    // as m_dlyTmps only shares variables with the same data type.
    std::map<std::pair<const AstNodeDType*, bool>, AstNBACommitQueueDType*> m_cqDTypeps;
    // Defer NBAs where needed (Scheme::Generic), which needs --timing
    const bool m_deferNbas = v3Global.opt.timing().isSetTrue();
    AstNbaCommit* m_nbaCommitp = nullptr;  // Commit of the updates deferred to the NBA region
    AstSenTree* m_nbaCommitSenTreep = nullptr;  // Sensitivities of m_nbaCommitp
    size_t m_nDeferred = 0;  // Number of updates deferred to the NBA region, for unique names
    bool m_nbaWakeCreated = false;  // Created the wake for updates deferred with a delay
    V3UniqueNames m_localNames{"__Vnba"};  // Names of Capture::Local variables
    std::vector<CallSite> m_callSites;  // All calls
    // Functions called from combinational logic, also through other functions
    std::unordered_set<const AstCFunc*> m_combFuncps;
    std::unordered_set<const AstCFunc*> m_deferringFuncps;  // Functions that may defer an NBA
    // Members updated by NBAs through handles or in interface functions, and non-static class
    // properties updated by NBAs
    std::unordered_set<const AstVar*> m_memberVarps;

    // STATE - for current visit position (use VL_RESTORER)
    AstActive* m_activep = nullptr;  // Current activate
    const AstCFunc* m_cfuncp = nullptr;  // Current public C Function
    AstNodeProcedure* m_procp = nullptr;  // Current process
    AstScope* m_scopep = nullptr;  // Current scope
    bool m_inLoop = false;  // True in for loops
    // True in suspendable processes, forks, initial blocks and functions, whose NBAs can execute
    // outside the 'nba' region
    bool m_inSuspendableOrFork = false;
    bool m_ignoreBlkAndNBlk = false;  // Suppress delayed assignment BLKANDNBLK
    bool m_inNonCombLogic = false;  // We are in non-combinational logic
    bool m_needsInitialTrigger = false;  // Whether a NodeProcedure needs a initial trigger
    std::vector<AstSenTree*> m_nbaEventSenTreeps;  // Sensitivities of '->>' in the process
    AstVarRef* m_currNbaLhsRefp = nullptr;  // Current NBA LHS variable reference

    // STATE - during NBA conversion (after visit)
    std::vector<NBA> m_nbas;  // AstAssignDly instances to lower at the end
    std::vector<AstVarScope*> m_vscps;  // Target variables on LHSs of NBAs
    AstAssignDly* m_nextDlyp = nullptr;  // The nextp of the previous AstAssignDly
    AstVarScope* m_prevVscp = nullptr;  // The target of the previous AstAssignDly

    // STATE - Statistic tracking
    VDouble0 m_nSchemeShadowVar;  // Number of variables using Scheme::ShadowVar
    VDouble0 m_nSchemeShadowVarMasked;  // Number of variabels using Scheme::ShadowVarMasked
    VDouble0 m_nSchemeFlagShared;  // Number of variables using Scheme::FlagShared
    VDouble0 m_nSchemeFlagUnique;  // Number of variables using Scheme::FlagUnique
    VDouble0 m_nSchemeValueQueuesWhole;  //  Number of variables using Scheme::ValueQueueWhole
    VDouble0 m_nSchemeValueQueuesPartial;  //  Number of variables using Scheme::ValueQueuePartial
    VDouble0 m_nSchemeGeneric;  // Number of variables using Scheme::Generic
    VDouble0 m_nSharedSetFlags;  // "Set" flags actually shared by Scheme::FlagShared variables
    VDouble0 m_nInitialNBA;  // Number of procedural blocks with initial NBA

    // METHODS

    // Return true iff a variable is assigned by both blocking and nonblocking
    // assignments. Issue BLKANDNBLK error if we can't prove the mixed
    // assignments are to independent bits and the blocking assignment can be
    // in combinational logic, which is something we can't safely implement
    // still.
    bool checkMixedUsage(const AstVarScope* vscp, bool isIntegralOrPacked) {

        struct Ref final {
            AstVarRef* m_refp;  // The reference
            bool m_inNonComb;  // True if known to be in non-combinational logic
            int m_lsb;  // LSB of accessed range
            int m_msb;  // MSB of accessed range
            Ref(AstVarRef* refp, bool inNonComb, int lsb, int msb)
                : m_refp{refp}
                , m_inNonComb{inNonComb}
                , m_lsb{lsb}
                , m_msb{msb} {}
        };

        std::vector<Ref> blkRefs;  // Blocking writes
        std::vector<Ref> nbaRefs;  // Non-blockign writes

        const int width = isIntegralOrPacked ? vscp->width() : 1;

        for (const auto& writeRef : m_writeRefs(vscp)) {
            int lsb = 0;
            int msb = width - 1;
            if (const AstSel* const selp = VN_CAST(writeRef.m_refp->backp(), Sel)) {
                if (VN_IS(selp->lsbp(), Const)) {
                    lsb = selp->lsbConst();
                    msb = selp->msbConst();
                }
            }
            // A function is combinational logic if called from such
            const bool inNonComb = writeRef.m_cfuncp ? !m_combFuncps.count(writeRef.m_cfuncp)
                                                     : writeRef.m_inNonComb;
            if (writeRef.m_isNBA) {
                nbaRefs.emplace_back(writeRef.m_refp, inNonComb, lsb, msb);
            } else {
                blkRefs.emplace_back(writeRef.m_refp, inNonComb, lsb, msb);
            }
        }
        // We only run this function on targets of NBAs, so there should be at least one...
        UASSERT_OBJ(!nbaRefs.empty(), vscp, "Did not record NBA write");
        // If no blocking upadte, then we are good
        if (blkRefs.empty()) return false;

        // If the blocking assignment is in non-combinational logic (i.e.:
        // in logic that has an explicit trigger), then we can safely
        // implement it (there is no race between clocked logic and post
        // scheduled logic), so need not error
        blkRefs.erase(std::remove_if(blkRefs.begin(), blkRefs.end(),
                                     [](const Ref& ref) { return ref.m_inNonComb; }),
                      blkRefs.end());

        // If nothing left, then we need not error
        if (blkRefs.empty()) return true;

        // If not a packed variable, warn here as we can't prove independence
        if (!isIntegralOrPacked) {
            const Ref& blkRef = blkRefs.front();
            const Ref& nbaRef = nbaRefs.front();
            vscp->v3warn(
                BLKANDNBLK,
                "Unsupported: Blocking and non-blocking assignments to same non-packed variable: "
                    << vscp->varp()->prettyNameQ() << '\n'
                    << vscp->warnContextPrimary() << '\n'
                    << blkRef.m_refp->warnOther() << "... Location of blocking assignment\n"
                    << blkRef.m_refp->warnContextSecondary() << '\n'
                    << nbaRef.m_refp->warnOther() << "... Location of nonblocking assignment\n"
                    << nbaRef.m_refp->warnContextSecondary());
            return true;
        }

        // We need to error if we can't prove the written bits are independent

        // Sort refs by interval
        const auto lessThanRef = [](const Ref& a, const Ref& b) {
            if (a.m_lsb != b.m_lsb) return a.m_lsb < b.m_lsb;
            return a.m_msb < b.m_msb;
        };
        std::stable_sort(blkRefs.begin(), blkRefs.end(), lessThanRef);
        std::stable_sort(nbaRefs.begin(), nbaRefs.end(), lessThanRef);
        // Iterate both vectors, checking for overlap
        auto bIt = blkRefs.begin();
        auto nIt = nbaRefs.begin();
        while (bIt != blkRefs.end() && nIt != nbaRefs.end()) {
            if (lessThanRef(*bIt, *nIt)) {
                if (nIt->m_lsb <= bIt->m_msb) break;  // Stop on Overlap
                ++bIt;
            } else {
                if (bIt->m_lsb <= nIt->m_msb) break;  // Stop on Overlap
                ++nIt;
            }
        }

        // If we found an overlapping range that cannot be safely implemented, then wran...
        if (bIt != blkRefs.end() && nIt != nbaRefs.end()) {
            const Ref& blkRef = *bIt;
            const Ref& nbaRef = *nIt;
            vscp->v3warn(BLKANDNBLK, "Unsupported: Blocking and non-blocking assignments to "
                                     "potentially overlapping bits of same packed variable: "
                                         << vscp->varp()->prettyNameQ() << '\n'
                                         << vscp->warnContextPrimary() << '\n'
                                         << blkRef.m_refp->warnOther()
                                         << "... Location of blocking assignment" << " (bits ["
                                         << blkRef.m_msb << ":" << blkRef.m_lsb << "])\n"
                                         << blkRef.m_refp->warnContextSecondary() << '\n'
                                         << nbaRef.m_refp->warnOther()
                                         << "... Location of nonblocking assignment" << " (bits ["
                                         << nbaRef.m_msb << ":" << nbaRef.m_lsb << "])\n"
                                         << nbaRef.m_refp->warnContextSecondary());
        }

        return true;
    }

    // Choose the NBA scheme used for the given variable.
    Scheme chooseScheme(const AstVarScope* vscp, const VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::Undecided, vscp, "NBA scheme already decided");

        // The 'pre' logic of most schemes would undo the updates of NBAs that can execute outside
        // the 'nba' region (see m_inSuspendableOrFork). With --timing, defer them to the NBA
        // region, and so the other NBAs to the same variable too, to keep them in order.
        // Likewise if an NBA through a virtual interface, or in a function of an interface, might
        // update the same variable.
        if (m_deferNbas && (vscpInfo.m_inSuspOrFork || m_memberVarps.count(vscp->varp()))) {
            return Scheme::Generic;
        }

        const AstNodeDType* const dtypep = vscp->dtypep()->skipRefp();
        // Unpacked arrays
        if (const AstUnpackArrayDType* const uaDTypep = VN_CAST(dtypep, UnpackArrayDType)) {
            // Basic underlying type of elements, if any.
            const AstBasicDType* const basicp = uaDTypep->basicp();
            // Arrays with compound element types, e.g. unpacked structs, are only supported in
            // loops by the generic scheme. With --timing, use it for them anywhere, rather than
            // copying all of them in and out whenever triggered.
            const bool compoundElements
                = !basicp
                  || !(basicp->isIntegralOrPacked() || basicp->isDouble() || basicp->isString());
            if (m_deferNbas && compoundElements) return Scheme::Generic;
            // If whole array is target of NBA, use ShadowVar, but not in an initial block (only
            // without --timing here), which executes outside the 'nba' region, so its 'pre' logic
            // would overwrite the value it writes in the shadow variable
            if (vscpInfo.m_whole) {
                return vscpInfo.m_inSuspOrFork ? Scheme::FlagUnique : Scheme::ShadowVar;
            }
            // In a loop, we must have a dynamic commit queue. (Also works in initial blocks)
            if (vscpInfo.m_inLoop) {
                if (compoundElements) return Scheme::UnsupportedCompoundArrayInLoop;
                if (vscpInfo.m_partial) return Scheme::ValueQueuePartial;
                return Scheme::ValueQueueWhole;
            }
            // An initial block executes outside the 'nba' region, so the 'pre' logic of the other
            // schemes would undo its updates. The unique flag scheme has none.
            if (vscpInfo.m_inSuspOrFork) return Scheme::FlagUnique;
            // Otherwise if an array of packed/basic elements, use the shared flag scheme
            if (basicp) return Scheme::FlagShared;
            // Finally fall back on the shadow variable scheme, which will be slow
            return Scheme::ShadowVar;
        }

        // Likewise, the 'pre' logic of the shadow variable scheme would undo the updates of an
        // initial block, so use the unique flag scheme
        if (vscpInfo.m_inSuspOrFork) return Scheme::FlagUnique;

        // With --timing, update an unpacked struct or union, or a dynamically sized variable, with
        // the generic scheme, rather than copying all of it in and out whenever triggered. It only
        // writes what the NBA updates, so blocking assignments to other parts are fine too.
        if (m_deferNbas
            && (dtypep->isDynamicallySized()
                || (VN_IS(dtypep, NodeUOrStructDType) && dtypep->isCompound()))) {
            return Scheme::Generic;
        }

        const bool isIntegralOrPacked = dtypep->isIntegralOrPacked();
        // Check for mixed usage (this also warns if not OK)
        if (checkMixedUsage(vscp, isIntegralOrPacked)) {
            // If it's a variable updated by both blocking and non-blocking
            // assignments, use the ShadowVarMasked schem if masked update is
            // possible. This can handle blocking and non-blocking updates to
            // inpdendent parts correctly at run-time, and always works, even
            // in loops or other dynamic context.
            if (isIntegralOrPacked) return Scheme::ShadowVarMasked;
            // If it's inside a loop, use Scheme::ShadowVar, which is safe,
            // but will generate incorrect code if a partial update is used
            if (vscpInfo.m_inLoop) return Scheme::ShadowVar;
            // Otherwise (for not packed variables), use the FlagUnique scheme,
            // which at least handles partial updates correctly, but might break
            // in loops or other dynamic context
            return Scheme::FlagUnique;
        }

        // Otherwise use the simple shadow variable scheme
        return Scheme::ShadowVar;
    }

    // Given an expression 'exprp', return a new expression that always evaluates to the
    // value of the given expression at this point in the program. That is:
    // - If given a non-constant expression, create a new temporary AstVarScope under the given
    //   'scopep', with the given 'name', assign the expression to it, and return a read reference
    //   to the new AstVarScope.
    // - If given a constant, just return that constant.
    // New statements are inserted before 'insertp'. 'capture' says where the value is kept.
    AstNodeExpr* captureVal(AstScope* const scopep, AstNodeStmt* const insertp,
                            AstNodeExpr* const exprp, const std::string& name,
                            Capture capture = Capture::Shared) {
        UASSERT_OBJ(!exprp->backp(), exprp, "Should have been unlinked");
        FileLine* const flp = exprp->fileline();
        if (VN_IS(exprp, Const)) return exprp;
        // TODO: there are some const variables that could be simply referenced here
        AstVarScope* tmpVscp;
        if (capture == Capture::Local) {
            AstVar* const varp
                = new AstVar{flp, VVarType::BLOCKTEMP, m_localNames.get(name), exprp->dtypep()};
            varp->funcLocal(true);
            insertp->addHereThisAsNext(varp);
            tmpVscp = new AstVarScope{flp, scopep, varp};
            scopep->addVarsp(tmpVscp);
        } else {
            tmpVscp = m_dlyTmps.make(flp, scopep, exprp->dtypep(), name);
            if (capture == Capture::ForkByValue) tmpVscp->forkByValue(true);
        }
        insertp->addHereThisAsNext(
            new AstAssign{flp, new AstVarRef{flp, tmpVscp, VAccess::WRITE}, exprp});
        return new AstVarRef{flp, tmpVscp, VAccess::READ};
    };

    // Similar to 'captureVal', but captures an LValue expression. That is, the returned
    // expression will reference the same location as the input expression, at this point in the
    // program.
    AstNodeExpr* captureLhs(AstScope* const scopep, AstNodeStmt* const insertp,
                            AstNodeExpr* const lhsp, const std::string& baseName,
                            Capture capture = Capture::Shared) {
        UASSERT_OBJ(!lhsp->backp(), lhsp, "Should have been unlinked");
        // Running node pointer
        AstNodeExpr* nodep = lhsp;
        // Capture AstSel indices - there should be only one
        if (AstSel* const selp = VN_CAST(nodep, Sel)) {
            const std::string tmpName{"Lsb" + baseName};
            selp->lsbp(
                captureVal(scopep, insertp, selp->lsbp()->unlinkFrBack(), tmpName, capture));
            // Continue with target
            nodep = selp->fromp();
        }
        UASSERT_OBJ(!VN_IS(nodep, Sel), lhsp, "Multiple 'AstSel' applied to LHS reference");
        // Capture the indices of selects - might be many, also below struct members. If a handle
        // selects the instance the target is a member of, capture the handle instead, as it is
        // only read, to select the target when the NBA is executed (IEEE 1800-2023 10.4.2).
        size_t nArraySels = 0;
        while (true) {
            if (AstNodeSel* const selp = VN_CAST(nodep, NodeSel)) {
                const std::string tmpName{"Dim" + std::to_string(nArraySels++) + baseName};
                selp->bitp(
                    captureVal(scopep, insertp, selp->bitp()->unlinkFrBack(), tmpName, capture));
                nodep = selp->fromp();
            } else if (AstGetcRefN* const selp = VN_CAST(nodep, GetcRefN)) {
                // A character of a string
                const std::string tmpName{"Dim" + std::to_string(nArraySels++) + baseName};
                selp->rhsp(
                    captureVal(scopep, insertp, selp->rhsp()->unlinkFrBack(), tmpName, capture));
                nodep = selp->lhsp();
            } else if (const AstStructSel* const selp = VN_CAST(nodep, StructSel)) {
                nodep = selp->fromp();
            } else if (AstMemberSel* const selp = VN_CAST(nodep, MemberSel)) {
                AstNodeExpr* const handlep = selp->fromp()->unlinkFrBack();
                V3LinkLValue::linkLValueSet(handlep, VAccess::READ);
                AstVarRef* const refp = VN_AS(
                    captureVal(scopep, insertp, handlep, "Handle" + baseName, capture), VarRef);
                refp->varp()->setIgnorePostWrite();
                // Like the handle it replaces, mark it written, as is the member it selects
                refp->access(selp->access());
                selp->fromp(refp);
                return lhsp;
            } else {
                break;
            }
        }
        // What remains must be the variable, or some sort of select, we assume can reuse it
        UASSERT_OBJ(nodep->isPure(), lhsp, "Malformed LHS in NBA");
        // Now have been converted to use the captured values
        return lhsp;
    }

    // Create a temporary variable in the given 'scopep', with the given 'name', and with 'dtypep'
    // type, with the bits selected by 'sLsbp'/'sWidthp' set to 'valuep', other bits set to zero.
    // Insert new statements before 'insertp'.
    // Returns a read reference to the temporary variable.
    AstVarRef* createWidened(FileLine* flp, AstScope* scopep, AstNodeDType* dtypep,
                             AstNodeExpr* sLsbp, int sWidth, const std::string& name,
                             AstNodeExpr* valuep, AstNode* insertp) {
        // Create temporary variable.
        AstVarScope* const tp = m_dlyTmps.make(flp, scopep, dtypep, name);
        // Zero it
        AstConst* const zerop = new AstConst{flp, AstConst::DTyped{}, dtypep};
        zerop->num().setAllBits0();
        insertp->addHereThisAsNext(
            new AstAssign{flp, new AstVarRef{flp, tp, VAccess::WRITE}, zerop});
        // Set the selected bits to 'valuep'
        AstSel* const selp = new AstSel{flp, new AstVarRef{flp, tp, VAccess::WRITE},
                                        sLsbp->cloneTreePure(true), sWidth};
        insertp->addHereThisAsNext(new AstAssign{flp, selp, valuep});
        // This is the expression to get the value of the temporary
        return new AstVarRef{flp, tp, VAccess::READ};
    }

    // Scheme::ShadowVar
    void prepareSchemeShadowVar(AstVarScope* vscp, VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::ShadowVar, vscp, "Inconsistent NBA scheme");
        FileLine* const flp = vscp->fileline();
        AstScope* const scopep = vscp->scopep();
        // Create the shadow variable
        const std::string name = "_" + vscp->varp()->shortName();
        AstVarScope* const shadowVscp = m_dlyTmps.make(flp, scopep, vscp->dtypep(), name);
        vscpInfo.shadowVariableKit().vscp = shadowVscp;
        // Mark both for V3LifePsot
        vscp->optimizeLifePost(true);
        shadowVscp->optimizeLifePost(true);
        // Create the AstActive for the Pre/Post logic
        AstActive* const activep = new AstActive{flp, "nba-shadow-variable", vscpInfo.senTreep()};
        activep->senTreeStorep(vscpInfo.senTreep());
        scopep->addBlocksp(activep);
        // Add 'Pre' scheduled 'shadowVariable = originalVariable' assignment
        AstAlwaysPre* const prep = new AstAlwaysPre{flp};
        activep->addStmtsp(prep);
        prep->addStmtsp(new AstAssign{flp, new AstVarRef{flp, shadowVscp, VAccess::WRITE},
                                      new AstVarRef{flp, vscp, VAccess::READ}});
        // Add 'Post' scheduled 'originalVariable = shadowVariable' assignment
        AstAlwaysPost* const postp = new AstAlwaysPost{flp};
        activep->addStmtsp(postp);
        postp->addStmtsp(new AstAssign{flp, new AstVarRef{flp, vscp, VAccess::WRITE},
                                       new AstVarRef{flp, shadowVscp, VAccess::READ}});
    }
    void convertSchemeShadowVar(AstAssignDly* nodep, AstVarScope* vscp, VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::ShadowVar, vscp, "Inconsistent NBA scheme");
        AstVarScope* const shadowVscp = vscpInfo.shadowVariableKit().vscp;

        // Replace the write ref on the LHS with the shadow variable
        nodep->lhsp()->foreach([&](AstVarRef* const refp) {
            if (!refp->access().isWriteOnly()) return;
            UASSERT_OBJ(refp->varScopep() == vscp, nodep, "NBA not setting expected variable");
            refp->varScopep(shadowVscp);
            refp->varp(shadowVscp->varp());
        });
    }

    // Scheme::ShadowVarMasked
    void prepareSchemeShadowVarMasked(AstVarScope* vscp, VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::ShadowVarMasked, vscp, "Inconsistent NBA scheme");
        FileLine* const flp = vscp->fileline();
        AstScope* const scopep = vscp->scopep();
        // Create the shadow variable
        const std::string shadowName = "_" + vscp->varp()->shortName();
        AstVarScope* const shadowVscp = m_dlyTmps.make(flp, scopep, vscp->dtypep(), shadowName);
        vscpInfo.shadowVarMaskedKit().vscp = shadowVscp;
        // Create the makk variable
        const std::string maskName = "Mask__" + vscp->varp()->shortName();
        AstVarScope* const maskVscp = m_dlyTmps.make(flp, scopep, vscp->dtypep(), maskName);
        maskVscp->varp()->setIgnorePostWrite();
        vscpInfo.shadowVarMaskedKit().maskp = maskVscp;
        // Create the AstActive for the Post logic
        AstActive* const activep
            = new AstActive{flp, "nba-shadow-var-masked", vscpInfo.senTreep()};
        activep->senTreeStorep(vscpInfo.senTreep());
        scopep->addBlocksp(activep);
        // Add 'Post' scheduled process for the commit and mask clear
        AstAlwaysPost* const postp = new AstAlwaysPost{flp};
        activep->addStmtsp(postp);
        // Add the commit - vscp = (shadowVscp & maskVscp) | (vscp & ~maskVscp);
        postp->addStmtsp(new AstAssign{
            flp, new AstVarRef{flp, vscp, VAccess::WRITE},
            new AstOr{flp,
                      new AstAnd{flp, new AstVarRef{flp, shadowVscp, VAccess::READ},
                                 new AstVarRef{flp, maskVscp, VAccess::READ}},
                      new AstAnd{flp, new AstVarRef{flp, vscp, VAccess::READ},
                                 new AstNot{flp, new AstVarRef{flp, maskVscp, VAccess::READ}}}}});
        vscp->varp()->setIgnorePostRead();
        // Clar the mask - maskVscp = '0;
        postp->addStmtsp(
            new AstAssign{flp, new AstVarRef{flp, maskVscp, VAccess::WRITE},
                          new AstConst{flp, AstConst::WidthedValue{}, maskVscp->width(), 0}});
    }
    void convertSchemeShadowVarMasked(AstAssignDly* nodep, AstVarScope* vscp,
                                      VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::ShadowVarMasked, vscp, "Inconsistent NBA scheme");
        AstVarScope* const shadowVscp = vscpInfo.shadowVarMaskedKit().vscp;
        AstVarScope* const maskVscp = vscpInfo.shadowVarMaskedKit().maskp;

        AstNodeExpr* lhsClonep = nodep->lhsp()->cloneTree(false);

        // Replace the write ref on the LHS with the shadow variable
        nodep->lhsp()->foreach([&](AstVarRef* const refp) {
            if (!refp->access().isWriteOnly()) return;
            UASSERT_OBJ(refp->varScopep() == vscp, nodep, "NBA not setting expected variable");
            refp->varScopep(shadowVscp);
            refp->varp(shadowVscp->varp());
        });
        // Set the same bits in the mask to 1
        lhsClonep->foreach([&](AstVarRef* const refp) {
            if (!refp->access().isWriteOnly()) return;
            UASSERT_OBJ(refp->varScopep() == vscp, nodep, "NBA not setting expected variable");
            refp->varScopep(maskVscp);
            refp->varp(maskVscp->varp());
        });
        FileLine* const flp = nodep->fileline();
        AstConst* const onesp = new AstConst{flp, AstConst::DTyped{}, lhsClonep->dtypep()};
        onesp->num().setAllBits1();
        nodep->addNextHere(new AstAssign{flp, lhsClonep, onesp});
    }

    // Scheme::FlagShared
    void prepareSchemeFlagShared(AstVarScope* vscp, VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::FlagShared, vscp, "Inconsistent NBA scheme");
        FileLine* const flp = vscp->fileline();
        AstScope* const scopep = vscp->scopep();
        // Create the AstActive for the Pre/Post logic
        AstActive* const activep = new AstActive{flp, "nba-flag-shared", vscpInfo.senTreep()};
        activep->senTreeStorep(vscpInfo.senTreep());
        scopep->addBlocksp(activep);
        vscpInfo.flagSharedKit().activep = activep;
        // Add 'Post' scheduled process to be populated later
        AstAlwaysPost* const postp = new AstAlwaysPost{flp};
        activep->addStmtsp(postp);
        vscpInfo.flagSharedKit().postp = postp;
        // Initialize
        vscpInfo.flagSharedKit().commitFlagp = nullptr;
        vscpInfo.flagSharedKit().commitIfp = nullptr;
    }
    void convertSchemeFlagShared(AstAssignDly* nodep, AstVarScope* vscp, VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::FlagShared, vscp, "Inconsistent NBA scheme");
        FileLine* const flp = vscp->fileline();
        AstScope* const scopep = VN_AS(nodep->user2p(), Scope);

        // Base name suffix for signals constructed below
        const std::string baseName = "__" + vscp->varp()->shortName();

        // Unlink and capture the RHS value
        AstNodeExpr* const capturedRhsp
            = captureVal(scopep, nodep, nodep->rhsp()->unlinkFrBack(), "Val" + baseName);

        // Unlink and capture the LHS reference
        AstNodeExpr* const capturedLhsp
            = captureLhs(scopep, nodep, nodep->lhsp()->unlinkFrBack(), baseName);

        // Is this NBA adjacent after the previously processed NBA?
        const bool consecutive = nodep == m_nextDlyp;
        m_nextDlyp = VN_CAST(nodep->nextp(), AssignDly);

        VarScopeInfo* const prevVscpInfop = consecutive ? &m_vscpInfo(m_prevVscp) : nullptr;

        // We can reuse the flag of the previous assignment if:
        const bool reuseTheFlag =
            // Consecutive NBAs
            consecutive
            // ... that use the same scheme
            && prevVscpInfop->m_scheme == Scheme::FlagShared
            // ... and are in the same scope as the target variable
            && scopep == vscp->scopep()
            // ... and share the same overall update domain
            && prevVscpInfop->senTreep()->sameTree(vscpInfo.senTreep());

        if (!reuseTheFlag) {
            // Create new flag
            AstVarScope* const flagVscp = m_dlyTmps.make(flp, scopep, 1, "Set" + baseName);
            // Set the flag at the original NBA
            nodep->addHereThisAsNext(  //
                new AstAssign{flp, new AstVarRef{flp, flagVscp, VAccess::WRITE},
                              new AstConst{flp, AstConst::BitTrue{}}});
            // Add the 'Pre' scheduled reset for the flag
            AstAlwaysPre* const prep = new AstAlwaysPre{flp};
            vscpInfo.flagSharedKit().activep->addStmtsp(prep);
            prep->addStmtsp(new AstAssign{flp, new AstVarRef{flp, flagVscp, VAccess::WRITE},
                                          new AstConst{flp, AstConst::BitFalse{}}});
            // Add the 'Post' scheduled commit
            AstIf* const ifp = new AstIf{flp, new AstVarRef{flp, flagVscp, VAccess::READ}};
            vscpInfo.flagSharedKit().postp->addStmtsp(ifp);
            vscpInfo.flagSharedKit().commitFlagp = flagVscp;
            vscpInfo.flagSharedKit().commitIfp = ifp;
        } else {
            if (vscp != m_prevVscp) {
                // Different variable, ensure the commit block exists for this variable,
                // can reuse existing one with the same flag, otherwise create a new one.
                AstVarScope* const flagVscp = prevVscpInfop->flagSharedKit().commitFlagp;
                UASSERT_OBJ(flagVscp, nodep, "Commit flag of previous assignment should exist");
                if (vscpInfo.flagSharedKit().commitFlagp != flagVscp) {
                    AstIf* const ifp = new AstIf{flp, new AstVarRef{flp, flagVscp, VAccess::READ}};
                    vscpInfo.flagSharedKit().postp->addStmtsp(ifp);
                    vscpInfo.flagSharedKit().commitFlagp = flagVscp;
                    vscpInfo.flagSharedKit().commitIfp = ifp;
                }
            } else {
                // Same variable, reuse the commit block of the previous assignment
                vscpInfo.flagSharedKit().commitFlagp = prevVscpInfop->flagSharedKit().commitFlagp;
                vscpInfo.flagSharedKit().commitIfp = prevVscpInfop->flagSharedKit().commitIfp;
            }
            ++m_nSharedSetFlags;
        }
        // Commit the captured value to the captured destination
        vscpInfo.flagSharedKit().commitIfp->addThensp(
            new AstAssign{flp, capturedLhsp, capturedRhsp});

        // Remember the variable for the next NBA
        m_prevVscp = vscp;

        // Delete original NBA
        VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
    }

    // Scheme::FlagUnique
    void prepareSchemeFlagUnique(AstVarScope* vscp, VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::FlagUnique, vscp, "Inconsistent NBA scheme");
        FileLine* const flp = vscp->fileline();
        AstScope* const scopep = vscp->scopep();
        // Create the AstActive for the Pre/Post logic
        AstActive* const activep = new AstActive{flp, "nba-flag-unique", vscpInfo.senTreep()};
        activep->senTreeStorep(vscpInfo.senTreep());
        scopep->addBlocksp(activep);
        // Add 'Post' scheduled process to be populated later
        AstAlwaysPost* const postp = new AstAlwaysPost{flp};
        activep->addStmtsp(postp);
        vscpInfo.flagUniqueKit().postp = postp;
    }
    void convertSchemeFlagUnique(AstAssignDly* nodep, AstVarScope* vscp, VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::FlagUnique, vscp, "Inconsistent NBA scheme");
        FileLine* const flp = vscp->fileline();
        AstScope* const scopep = VN_AS(nodep->user2p(), Scope);

        // Base name suffix for signals constructed below
        const std::string baseName = "__" + vscp->varp()->shortName();

        // Unlink and capture the RHS value
        AstNodeExpr* const capturedRhsp
            = captureVal(scopep, nodep, nodep->rhsp()->unlinkFrBack(), "Val" + baseName);

        // Unlink and capture the LHS reference
        AstNodeExpr* const capturedLhsp
            = captureLhs(scopep, nodep, nodep->lhsp()->unlinkFrBack(), baseName);

        // Create new flag
        AstVarScope* const flagVscp = m_dlyTmps.make(flp, scopep, 1, "Set" + baseName);
        flagVscp->varp()->setIgnorePostWrite();
        // Set the flag at the original NBA
        nodep->addHereThisAsNext(  //
            new AstAssign{flp, new AstVarRef{flp, flagVscp, VAccess::WRITE},
                          new AstConst{flp, AstConst::BitTrue{}}});
        // Add the 'Post' scheduled commit
        AstIf* const ifp = new AstIf{flp, new AstVarRef{flp, flagVscp, VAccess::READ}};
        vscpInfo.flagUniqueKit().postp->addStmtsp(ifp);
        // Immediately clear the flag
        ifp->addThensp(new AstAssign{flp, new AstVarRef{flp, flagVscp, VAccess::WRITE},
                                     new AstConst{flp, AstConst::BitFalse{}}});
        // Commit the value
        ifp->addThensp(new AstAssign{flp, capturedLhsp, capturedRhsp});

        // Delete original NBA
        VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
    }

    // Scheme::ValueQueuePartial/Scheme::ValueQueueWhole
    template <bool N_Partial>
    void prepareSchemeValueQueue(AstVarScope* vscp, VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(N_Partial ? vscpInfo.m_scheme == Scheme::ValueQueuePartial
                              : vscpInfo.m_scheme == Scheme::ValueQueueWhole,
                    vscp, "Inconsistent NBA scheme");
        FileLine* const flp = vscp->fileline();
        AstScope* const scopep = vscp->scopep();

        // Create the commit queue variable
        AstNodeDType* const elemDTypep = vscp->dtypep()->skipRefp();
        AstNBACommitQueueDType*& cqDTypep = m_cqDTypeps[{elemDTypep, N_Partial}];
        if (!cqDTypep) {
            cqDTypep = new AstNBACommitQueueDType{flp, elemDTypep, N_Partial};
            v3Global.rootp()->typeTablep()->addTypesp(cqDTypep);
        }
        const std::string name = "CommitQueue__" + vscp->varp()->shortName();
        AstVarScope* const queueVscp = m_dlyTmps.make(flp, scopep, cqDTypep, name);
        queueVscp->varp()->noReset(true);
        queueVscp->varp()->setIgnorePostWrite();
        vscpInfo.valueQueueKit().vscp = queueVscp;
        // Create the AstActive for the Post logic
        AstActive* const activep
            = new AstActive{flp, "nba-value-queue-whole", vscpInfo.senTreep()};
        activep->senTreeStorep(vscpInfo.senTreep());
        scopep->addBlocksp(activep);
        // Add 'Post' scheduled process for the commit
        AstAlwaysPost* const postp = new AstAlwaysPost{flp};
        activep->addStmtsp(postp);
        // Add the commit
        AstCMethodHard* const callp = new AstCMethodHard{
            flp, new AstVarRef{flp, queueVscp, VAccess::READWRITE}, VCMethod::NBA_COMMIT};
        callp->dtypeSetVoid();
        // TODO: this is a partial update, so must be READWRITE, but that breaks scheduling
        callp->addPinsp(new AstVarRef{flp, vscp, VAccess::WRITE});
        postp->addStmtsp(callp->makeStmt());
    }

    void convertSchemeValueQueue(AstAssignDly* nodep, AstVarScope* vscp, VarScopeInfo& vscpInfo,
                                 bool partial) {
        UASSERT_OBJ(partial ? vscpInfo.m_scheme == Scheme::ValueQueuePartial
                            : vscpInfo.m_scheme == Scheme::ValueQueueWhole,
                    vscp, "Inconsistent NBA scheme");
        FileLine* const flp = vscp->fileline();
        AstScope* const scopep = VN_AS(nodep->user2p(), Scope);

        // Base name suffix for signals constructed below
        const std::string baseName = "__" + vscp->varp()->shortName();

        // Unlink and capture the RHS value
        AstNodeExpr* const capturedRhsp
            = captureVal(scopep, nodep, nodep->rhsp()->unlinkFrBack(), "Val" + baseName);

        // Unlink and capture the LHS reference
        AstNodeExpr* const capturedLhsp
            = captureLhs(scopep, nodep, nodep->lhsp()->unlinkFrBack(), baseName);

        // RHS value (can be widened/masked iff Partial)
        AstNodeExpr* valuep = capturedRhsp;
        // RHS mask (iff Partial)
        AstNodeExpr* maskp = nullptr;

        // Running node for LHS deconstruction
        AstNodeExpr* lhsNodep = capturedLhsp;

        // If partial updates are required, construct the mask and the widened value
        if (partial) {
            // Type of array element
            AstNodeDType* const eDTypep = [&]() -> AstNodeDType* {
                AstNodeDType* dtypep = vscp->dtypep()->skipRefp();
                while (AstUnpackArrayDType* const ap = VN_CAST(dtypep, UnpackArrayDType)) {
                    dtypep = ap->subDTypep()->skipRefp();
                }
                return dtypep;
            }();

            if (const AstSel* const lSelp = VN_CAST(lhsNodep, Sel)) {
                // This is a partial assignment.
                // Need to create a mask and widen the value to element size.
                lhsNodep = lSelp->fromp();
                AstNodeExpr* const sLsbp = lSelp->lsbp();
                const int sWidth = lSelp->widthConst();

                // Create mask value
                maskp = [&]() -> AstNodeExpr* {
                    // Constant mask we can compute here
                    if (const AstConst* const cLsbp = VN_CAST(sLsbp, Const)) {
                        AstConst* const cp = new AstConst{flp, AstConst::DTyped{}, eDTypep};
                        cp->num().setMask(sWidth, cLsbp->toSInt());
                        return cp;
                    }

                    // A non-constant mask we must compute at run-time.
                    AstConst* const onesp = new AstConst{flp, AstConst::WidthedValue{}, sWidth, 0};
                    onesp->num().setAllBits1();
                    return createWidened(flp, scopep, eDTypep, sLsbp, sWidth, "Mask" + baseName,
                                         onesp, nodep);
                }();

                // Adjust value to element size
                valuep = [&]() -> AstNodeExpr* {
                    // Constant value with constant select we can compute here
                    if (AstConst* const cValuep = VN_CAST(valuep, Const)) {
                        if (const AstConst* const cLsbp = VN_CAST(sLsbp, Const)) {
                            AstConst* const cp = new AstConst{flp, AstConst::DTyped{}, eDTypep};
                            cp->num().setAllBits0();
                            cp->num().opSelInto(cValuep->num(), cLsbp->toSInt(), sWidth);
                            VL_DO_DANGLING(valuep->deleteTree(), valuep);
                            return cp;
                        }
                    }

                    // A non-constant value we must adjust.
                    return createWidened(flp, scopep, eDTypep, sLsbp, sWidth,  //
                                         "Elem" + baseName, valuep, nodep);
                }();
            } else {
                // If this assignment is not partial, set mask to ones and we are done
                AstConst* const ones = new AstConst{flp, AstConst::DTyped{}, eDTypep};
                ones->num().setAllBits1();
                maskp = ones;
            }
        }

        // Extract array indices
        std::vector<AstNodeExpr*> idxps;
        {
            UASSERT_OBJ(VN_IS(lhsNodep, ArraySel), lhsNodep, "Unexpected LHS form");
            while (AstArraySel* const aSelp = VN_CAST(lhsNodep, ArraySel)) {
                idxps.emplace_back(aSelp->bitp()->unlinkFrBack());
                lhsNodep = aSelp->fromp();
            }
            UASSERT_OBJ(VN_IS(lhsNodep, VarRef), lhsNodep, "Unexpected LHS form");
            std::reverse(idxps.begin(), idxps.end());
        }

        // Done with the LHS at this point
        VL_DO_DANGLING(pushDeletep(capturedLhsp), capturedLhsp);

        // Enqueue the update at the site of the original NBA
        AstCMethodHard* const callp = new AstCMethodHard{
            flp, new AstVarRef{flp, vscpInfo.valueQueueKit().vscp, VAccess::READWRITE},
            VCMethod::NBA_ENQUEUE};
        callp->dtypeSetVoid();
        callp->addPinsp(valuep);
        if (partial) callp->addPinsp(maskp);
        for (AstNodeExpr* const indexp : idxps) callp->addPinsp(indexp);
        nodep->addHereThisAsNext(callp->makeStmt());

        // Delete original NBA
        VL_DO_DANGLING(pushDeletep(nodep->unlinkFrBack()), nodep);
    }

    // Scheme::Generic
    // Return the commit of the updates deferred to the NBA region, creating it on first use
    AstNbaCommit* getNbaCommit() {
        if (m_nbaCommitp) return m_nbaCommitp;
        v3Global.setUsesTiming();
        AstTopScope* const topScopep = v3Global.rootp()->topScopep();
        FileLine* const flp = topScopep->fileline();
        // Create the queue of deferred updates
        AstBasicDType* const dtypep
            = new AstBasicDType{flp, VBasicDTypeKwd::NBA_QUEUE, VSigning::UNSIGNED};
        v3Global.rootp()->typeTablep()->addTypesp(dtypep);
        AstVarScope* const queueVscp = topScopep->createTemp("__Vnba", dtypep);
        v3Global.rootp()->nbaQueuep(queueVscp);
        // Deferring an update must not put the logic in the 'act' region, as it would for feeding
        // the trigger of the commit below. V3OrderGraphBuilder still orders the commit after it.
        queueVscp->varp()->setIgnoreSchedWrite();
        // Create the AstActive for the commit, triggered when something was deferred, and with
        // the NBAs (see addNbaCommitSensitivity)
        AstCMethodHard* const nonEmptyp = new AstCMethodHard{
            flp, new AstVarRef{flp, queueVscp, VAccess::READ}, VCMethod::NBA_BECAME_NON_EMPTY};
        nonEmptyp->dtypeSetBit();
        m_nbaCommitSenTreep
            = new AstSenTree{flp, new AstSenItem{flp, VEdgeType::ET_TRUE, nonEmptyp}};
        AstActive* const activep = new AstActive{flp, "nba-deferred", m_nbaCommitSenTreep};
        activep->senTreeStorep(m_nbaCommitSenTreep);
        topScopep->scopep()->addBlocksp(activep);
        // Add 'Post' scheduled process for the commit
        AstAlwaysPost* const postp = new AstAlwaysPost{flp};
        activep->addStmtsp(postp);
        m_nbaCommitp = new AstNbaCommit{flp, new AstVarRef{flp, queueVscp, VAccess::READWRITE}};
        postp->addStmtsp(m_nbaCommitp);
        return m_nbaCommitp;
    }
    // The commit updates 'vscp', as far as scheduling is concerned
    void addNbaCommitTarget(AstVarScope* vscp) {
        getNbaCommit()->addTargetsp(new AstVarRef{vscp->fileline(), vscp, VAccess::WRITE});
    }
    // To commit the updates with the other NBAs, the commit also runs on 'senTreep', the
    // sensitivities of clocked logic deferring them
    void addNbaCommitSensitivity(const AstSenTree* senTreep) {
        getNbaCommit();  // Creates m_nbaCommitSenTreep
        m_nbaCommitSenTreep->addSensesp(senTreep->sensesp()->cloneTree(true));
        V3Const::constifyExpensiveEdit(m_nbaCommitSenTreep);
    }
    // Prepare deferring the update made by 'nodep', and return how to capture its operands. In a
    // function, they are locals of a C++ block, so jumps cannot skip their declarations.
    Capture prepareDeferred(AstNodeStmt* nodep, bool inFunc) {
        if (!inFunc) return Capture::ForkByValue;
        AstCLocalScope* const blockp = new AstCLocalScope{nodep->fileline(), nullptr};
        nodep->replaceWith(blockp);
        blockp->addStmtsp(nodep);
        return Capture::Local;
    }
    // An update deferred on its own, not by the scheme of its variable, is committed with the
    // NBAs of the clocked process, or of the callers of the function, it's in
    void noteDeferredHere() {
        if (m_activep && m_activep->sentreep()->hasClocked()) {
            addNbaCommitSensitivity(m_activep->sentreep());
        }
        if (m_cfuncp) m_deferringFuncps.insert(m_cfuncp);
    }
    // Make the delay scheduler wake when updates deferred with a delay are due, as nothing might
    // await it then, by registering the wake at the end of each time slot (see VlNbaQueue::wake)
    void createNbaWake() {
        if (m_nbaWakeCreated) return;
        m_nbaWakeCreated = true;
        AstNetlist* const netlistp = v3Global.rootp();
        FileLine* const flp = netlistp->topScopep()->fileline();
        // The delay scheduler, created by V3Timing for the delay
        const AstNodeExpr* const awaitingp = netlistp->delaySenTreep()->sensesp()->sensp();
        AstVarScope* const delaySchedp
            = VN_AS(VN_AS(awaitingp, CMethodHard)->fromp(), VarRef)->varScopep();
        AstCMethodHard* const wakep = new AstCMethodHard{
            flp, new AstVarRef{flp, getNbaCommit()->queuep()->varScopep(), VAccess::READ},
            VCMethod::NBA_WAKE, new AstVarRef{flp, delaySchedp, VAccess::READWRITE}};
        wakep->dtypeSetVoid();
        AstSenTree* const senTreep = new AstSenTree{flp, new AstSenItem{flp, AstSenItem::Combo{}}};
        AstActive* const activep = new AstActive{flp, "nba-wake", senTreep};
        activep->senTreeStorep(senTreep);
        activep->addStmtsp(new AstAlwaysPostponed{flp, wakep->makeStmt()});
        netlistp->topScopep()->scopep()->addBlocksp(activep);
    }
    // Return a fork running 'stmtsp' when the deferred updates are committed, after 'delayp' if
    // given
    AstFork* createDeferred(FileLine* flp, AstNode* stmtsp, AstNodeExpr* delayp = nullptr) {
        AstVarScope* const queueVscp = getNbaCommit()->queuep()->varScopep();
        AstCMethodHard* const deferp
            = new AstCMethodHard{flp, new AstVarRef{flp, queueVscp, VAccess::READWRITE},
                                 delayp ? VCMethod::NBA_DEFER_AFTER : VCMethod::NBA_DEFER, delayp};
        deferp->dtypeSetVoid();
        // V3SchedTiming makes the branch a coroutine. As V3Fork has already run, it starts at
        // once. It is not a subprocess either (IEEE 1800-2023 9.6.1, 9.6.3), as it has no
        // VlProcess.
        AstBegin* const beginp
            = new AstBegin{flp, "__VnbaDeferred_" + std::to_string(m_nDeferred++),
                           new AstCAwait{flp, deferp}, false};
        beginp->addStmtsp(stmtsp);
        AstFork* const forkp = new AstFork{flp, VJoinType::JOIN_NONE};
        forkp->addForksp(beginp);
        return forkp;
    }
    void prepareSchemeGeneric(AstVarScope* vscp, VarScopeInfo& vscpInfo) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::Generic, vscp, "Inconsistent NBA scheme");
        addNbaCommitTarget(vscp);
        if (const AstSenTree* const senTreep = vscpInfo.senTreep()) {
            addNbaCommitSensitivity(senTreep);
        }
    }
    void convertSchemeGeneric(AstAssignDly* nodep, AstVarScope* vscp, VarScopeInfo& vscpInfo,
                              bool inFunc) {
        UASSERT_OBJ(vscpInfo.m_scheme == Scheme::Generic, vscp, "Inconsistent NBA scheme");
        deferNba(nodep, vscp->varp(), inFunc);
    }
    // Defer the NBA 'nodep' updating 'varp', in a function if 'inFunc'
    void deferNba(AstAssignDly* nodep, const AstVar* varp, bool inFunc) {
        FileLine* const flp = nodep->fileline();
        AstScope* const scopep = VN_AS(nodep->user2p(), Scope);
        const Capture capture = prepareDeferred(nodep, inFunc);

        // Base name suffix for signals constructed below
        const std::string baseName = "__" + varp->shortName();

        // Unlink and capture the RHS value, for the fork to get by value
        AstNodeExpr* const capturedRhsp
            = captureVal(scopep, nodep, nodep->rhsp()->unlinkFrBack(), "Val" + baseName, capture);

        // Unlink and capture the LHS reference, for the fork to get by value
        AstNodeExpr* const capturedLhsp
            = captureLhs(scopep, nodep, nodep->lhsp()->unlinkFrBack(), baseName, capture);

        // Capture the delay too, in ticks, evaluated by the process executing the NBA
        // (IEEE 1800-2023 4.9.4)
        AstNodeExpr* delayp = nullptr;
        if (AstDelay* const controlp = VN_AS(nodep->timingControlp(), Delay)) {
            delayp = captureVal(scopep, nodep, controlp->lhsp()->unlinkFrBack(),
                                "Delay" + baseName, capture);
            createNbaWake();
        }

        // Replace the NBA with a fork updating the target on commit
        nodep->replaceWith(
            createDeferred(flp, new AstAssign{flp, capturedLhsp, capturedRhsp}, delayp));
        VL_DO_DANGLING(pushDeletep(nodep), nodep);
    }

    // Analyse the calls, also through other functions: find the functions called from
    // combinational logic, and mark the calls that may defer an NBA. Also commit the NBAs deferred
    // with the other NBAs of the clocked processes making these calls.
    void analyseCalls() {
        if (m_callSites.empty()) return;
        const std::unique_ptr<V3ClassGraph> classGraphp = V3ClassGraph::build(v3Global.rootp());
        // The functions each function calls, and the calls of each function, including virtual
        // calls that may call it
        std::unordered_map<const AstCFunc*, std::vector<const AstCFunc*>> calleesOf;
        std::unordered_map<const AstCFunc*, std::vector<const CallSite*>> callSitesOf;
        std::vector<const AstCFunc*> worklist;
        for (const CallSite& site : m_callSites) {
            const auto addCallee = [&](const AstCFunc* calleep) {
                callSitesOf[calleep].push_back(&site);
                if (site.callerp) {
                    calleesOf[site.callerp].push_back(calleep);
                } else if (site.inComb && m_combFuncps.insert(calleep).second) {
                    worklist.push_back(calleep);
                }
            };
            const auto& calleeps = classGraphp->getCallPossibleCFuncs(site.callp);
            if (calleeps.empty()) addCallee(site.callp->funcp());
            for (const AstCFunc* const calleep : calleeps) addCallee(calleep);
        }
        // The functions called from combinational logic, then those they call, and so on
        while (!worklist.empty()) {
            const AstCFunc* const funcp = worklist.back();
            worklist.pop_back();
            for (const AstCFunc* const calleep : calleesOf[funcp]) {
                if (m_combFuncps.insert(calleep).second) worklist.push_back(calleep);
            }
        }
        // Mark the calls of the functions deferring an NBA, then of their callers, and so on
        worklist.assign(m_deferringFuncps.begin(), m_deferringFuncps.end());
        while (!worklist.empty()) {
            const AstCFunc* const funcp = worklist.back();
            worklist.pop_back();
            for (const CallSite* const sitep : callSitesOf[funcp]) {
                sitep->callp->mayDefer(true);
                if (sitep->callerp && m_deferringFuncps.insert(sitep->callerp).second) {
                    worklist.push_back(sitep->callerp);
                }
            }
        }
        // Calls in processes
        for (const CallSite& site : m_callSites) {
            if (!site.callp->mayDefer() || !site.activep) continue;
            const AstSenTree* const senTreep = site.activep->sentreep();
            if (senTreep->hasCombo() || senTreep->hasHybrid()) {
                site.callp->v3warn(E_UNSUPPORTED, "Unsupported: Combinational logic calling a "
                                                  "function with a nonblocking assignment");
            } else if (senTreep->hasClocked()) {
                addNbaCommitSensitivity(senTreep);
            }
        }
    }

    // If the NBA with left hand side 'lhsp' updates a member reached through a handle, or a
    // non-static class property, return the member
    static const AstVar* updatedMember(const AstNodeExpr* lhsp) {
        while (true) {
            if (const AstSel* const selp = VN_CAST(lhsp, Sel)) {
                lhsp = selp->fromp();
            } else if (const AstNodeSel* const selp = VN_CAST(lhsp, NodeSel)) {
                lhsp = selp->fromp();
            } else if (const AstGetcRefN* const selp = VN_CAST(lhsp, GetcRefN)) {
                lhsp = selp->lhsp();
            } else if (const AstStructSel* const selp = VN_CAST(lhsp, StructSel)) {
                lhsp = selp->fromp();
            } else if (const AstMemberSel* const selp = VN_CAST(lhsp, MemberSel)) {
                return selp->varp();
            } else {
                break;
            }
        }
        const AstVarRef* const refp = VN_CAST(lhsp, VarRef);
        if (!refp) return nullptr;
        const AstVar* const varp = refp->varp();
        return varp->isClassMember() && !varp->lifetime().isStatic() ? varp : nullptr;
    }

    // Record where a variable is assigned
    void recordWriteRef(AstVarRef* nodep, bool nonBlocking) {
        // Ignore references in certain contexts
        if (m_ignoreBlkAndNBlk) return;
        // Ignore if it's an array
        // TODO: we do this because it used to be the previous behaviour.
        //       Is it still required, or should we warn for arrays as well?
        //       Scheduling is no different for them...
        //       Clarification: This is OK for arrays of primitive types, but
        //       arrays that use the ShadowVar scheme don't work...
        if (VN_IS(nodep->varScopep()->dtypep()->skipRefp(), UnpackArrayDType)) return;

        m_writeRefs(nodep->varScopep())
            .emplace_back(nodep, m_cfuncp, nonBlocking, m_inNonCombLogic);
    }

    template <typename Procedure_T>
    static bool isProcedureWithSentreep(const AstNodeProcedure* const nodep) {
        const Procedure_T* const procedurep = AstNode::cast<Procedure_T>(nodep);
        return procedurep && procedurep->sentreep();
    }

    // VISITORS
    void visit(AstNetlist* nodep) override {
        iterateChildren(nodep);
        analyseCalls();
        // The commit might update an interface member in any instance, as far as scheduling is
        // concerned. Those also updated directly are targets of their own scheme.
        if (!m_memberVarps.empty()) {
            nodep->foreach([&](AstVarScope* vscp) {
                if (m_memberVarps.count(vscp->varp()) && !m_vscpInfo(vscp).m_firstNbaRefp) {
                    addNbaCommitTarget(vscp);
                }
            });
        }
        // Decide which scheme to use for each variable and do the 'prepare' step
        for (AstVarScope* const vscp : m_vscps) {
            VarScopeInfo& vscpInfo = m_vscpInfo(vscp);
            vscpInfo.m_scheme = chooseScheme(vscp, vscpInfo);
            // Run 'prepare' step
            switch (vscpInfo.m_scheme) {
            case Scheme::Undecided:  // LCOV_EXCL_START
                UASSERT_OBJ(false, vscp, "Failed to choose NBA scheme");
                break;  // LCOV_EXCL_STOP
            case Scheme::UnsupportedCompoundArrayInLoop: {
                // Will report error at the site of the NBA
                break;
            }
            case Scheme::ShadowVar: {
                ++m_nSchemeShadowVar;
                prepareSchemeShadowVar(vscp, vscpInfo);
                break;
            }
            case Scheme::ShadowVarMasked: {
                ++m_nSchemeShadowVarMasked;
                prepareSchemeShadowVarMasked(vscp, vscpInfo);
                break;
            }
            case Scheme::FlagShared: {
                ++m_nSchemeFlagShared;
                prepareSchemeFlagShared(vscp, vscpInfo);
                break;
            }
            case Scheme::FlagUnique: {
                ++m_nSchemeFlagUnique;
                prepareSchemeFlagUnique(vscp, vscpInfo);
                break;
            }
            case Scheme::ValueQueueWhole: {
                ++m_nSchemeValueQueuesWhole;
                prepareSchemeValueQueue</* Partial: */ false>(vscp, vscpInfo);
                break;
            }
            case Scheme::ValueQueuePartial: {
                ++m_nSchemeValueQueuesPartial;
                prepareSchemeValueQueue</* Partial: */ true>(vscp, vscpInfo);
                break;
            }
            case Scheme::Generic: {
                ++m_nSchemeGeneric;
                prepareSchemeGeneric(vscp, vscpInfo);
                break;
            }
            }
        }
        // Convert all NBAs
        for (const NBA& nba : m_nbas) {
            AstAssignDly* const nbap = nba.nodep;
            AstVarScope* const vscp = nba.vscp;
            VarScopeInfo& vscpInfo = m_vscpInfo(vscp);
            // Run 'convert' step
            switch (vscpInfo.m_scheme) {
            case Scheme::Undecided: {  // LCOV_EXCL_START
                UASSERT_OBJ(false, vscp, "Unreachable");
                break;
            }  // LCOV_EXCL_STOP
            case Scheme::UnsupportedCompoundArrayInLoop: {
                // TODO: make this an E_UNSUPPORTED...
                nbap->v3warn(BLKLOOPINIT, "Unsupported: Non-blocking assignment to array with "
                                          "compound element type inside loop");
                break;
            }
            case Scheme::ShadowVar: {
                convertSchemeShadowVar(nbap, vscp, vscpInfo);
                break;
            }
            case Scheme::ShadowVarMasked: {
                convertSchemeShadowVarMasked(nbap, vscp, vscpInfo);
                break;
            }
            case Scheme::FlagShared: {
                convertSchemeFlagShared(nbap, vscp, vscpInfo);
                break;
            }
            case Scheme::FlagUnique: {
                convertSchemeFlagUnique(nbap, vscp, vscpInfo);
                break;
            }
            case Scheme::ValueQueueWhole: {
                convertSchemeValueQueue(nbap, vscp, vscpInfo, /* partial: */ false);
                break;
            }
            case Scheme::ValueQueuePartial:
                convertSchemeValueQueue(nbap, vscp, vscpInfo, /* partial: */ true);
                break;
            case Scheme::Generic: {
                convertSchemeGeneric(nbap, vscp, vscpInfo, nba.inFunc);
                break;
            }
            }
        }
    }
    void visit(AstScope* nodep) override {
        VL_RESTORER(m_scopep);
        m_scopep = nodep;
        iterateChildren(nodep);
    }
    void visit(AstActive* nodep) override {
        UASSERT_OBJ(!m_activep, nodep, "Should not nest");
        VL_RESTORER(m_activep);
        VL_RESTORER(m_ignoreBlkAndNBlk);
        VL_RESTORER(m_inNonCombLogic);
        m_activep = nodep;
        const AstSenTree* const senTreep = nodep->sentreep();
        m_ignoreBlkAndNBlk = senTreep->hasStatic() || senTreep->hasInitial();
        m_inNonCombLogic = senTreep->hasClocked();
        iterateChildren(nodep);
    }
    void visit(AstNodeProcedure* nodep) override {
        VL_RESTORER(m_needsInitialTrigger);
        VL_RESTORER_CLEAR(m_nbaEventSenTreeps);
        const size_t firstNBAAddedIndex = m_nbas.size();
        {
            VL_RESTORER(m_inSuspendableOrFork);
            VL_RESTORER(m_procp);
            VL_RESTORER(m_ignoreBlkAndNBlk);
            VL_RESTORER(m_inNonCombLogic);
            // When we are dealing with initial block we need to
            // treat it as suspendable when we meet a NBA
            m_inSuspendableOrFork = nodep->isSuspendable() || VN_IS(nodep, Initial);
            m_procp = nodep;
            if (nodep->isSuspendable()) {
                m_ignoreBlkAndNBlk = false;
                m_inNonCombLogic = true;
            }
            iterateChildren(nodep);
        }
        auto containsClocled = [](const AstSenItem* itemp) {
            while (itemp) {
                if (itemp->edgeType().clockedStmt()) return true;
                itemp = VN_AS(itemp->nextp(), SenItem);
            }
            return false;
        };
        const bool addInitialTrigger = m_needsInitialTrigger
                                       && !(isProcedureWithSentreep<AstAlways>(nodep)
                                            || isProcedureWithSentreep<AstAlwaysObserved>(nodep)
                                            || isProcedureWithSentreep<AstAlwaysReactive>(nodep))
                                       && !containsClocled(m_activep->sentreep()->sensesp());
        if (!addInitialTrigger) return;

        // Commit the NBAs in this process on the initial NBA trigger
        AstSenItem* const senItemp = new AstSenItem{nodep->fileline(), AstSenItem::InitialNBA{}};
        ++m_nInitialNBA;
        // Add it to all nba targets we gathered in this process
        for (size_t i = firstNBAAddedIndex; i < m_nbas.size(); ++i) {
            m_vscpInfo(m_nbas[i].vscp).addSensitivity(senItemp);
        }
        for (AstSenTree* const senTreep : m_nbaEventSenTreeps)
            senTreep->addSensesp(senItemp->cloneTree(true));
        // Done with these
        VL_DO_DANGLING(senItemp->deleteTree(), senItemp);
    }
    void visit(AstFork* nodep) override {
        VL_RESTORER(m_inSuspendableOrFork);
        VL_RESTORER(m_inNonCombLogic);
        m_inSuspendableOrFork = true;
        // Each branch runs as a process of its own (V3SchedTiming transformForks), so its
        // blocking assignments are not combinational logic, like a suspendable process
        m_inNonCombLogic = true;
        iterateChildren(nodep);
    }
    void visit(AstFireEvent* nodep) override {
        UASSERT_OBJ(v3Global.hasEvents(), nodep, "Inconsistent");
        FileLine* const flp = nodep->fileline();

        const AstVarRef* const vrefp = VN_CAST(nodep->operandp(), VarRef);
        // With --timing, fire on commit like the NBAs in this code (Scheme::Generic). So also an
        // event selected by a handle or an index, which are evaluated now.
        const bool deferred
            = nodep->isDelayed() && m_deferNbas && (m_inSuspendableOrFork || !vrefp);

        AstNodeExpr* eventp = nodep->operandp()->unlinkFrBack();
        if (deferred) {
            eventp = captureLhs(m_scopep, nodep, eventp, "__event",
                                prepareDeferred(nodep, m_cfuncp != nullptr));
        }

        // Enqueue for clearing 'triggered' state on next eval
        AstCStmt* const cstmtp = new AstCStmt{flp};
        cstmtp->add("vlSymsp->fireEvent(");
        cstmtp->add(eventp);
        cstmtp->add(");");

        AstNode* newp = cstmtp;
        if (deferred) {
            // The commit fires the event, as far as scheduling is concerned, if a variable
            AstNodeExpr* basep = eventp;
            while (AstNodeSel* const selp = VN_CAST(basep, NodeSel)) basep = selp->fromp();
            if (AstVarRef* const refp = VN_CAST(basep, VarRef)) {
                addNbaCommitTarget(refp->varScopep());
            }
            noteDeferredHere();
            newp = createDeferred(flp, cstmtp);
        } else if (nodep->isDelayed() && (m_cfuncp || !vrefp)) {
            // These are deferred with --timing
            nodep->v3warn(E_NOTIMING, "Nonblocking event trigger "
                                          << (m_cfuncp ? "in a non-inlined function/task"
                                                       : "of a class or interface member or "
                                                         "array element")
                                          << " requires --timing");
        } else if (nodep->isDelayed()) {
            const std::string newvarname = "_" + vrefp->varp()->shortName();
            AstVarScope* const dlyvscp
                = m_dlyTmps.make(flp, vrefp->varScopep()->scopep(), 1, newvarname);

            const auto dlyRef = [=](VAccess access) {  //
                return new AstVarRef{flp, dlyvscp, access};
            };

            AstAlwaysPost* const postp = new AstAlwaysPost{flp};
            AstIf* const ifp = new AstIf{flp, dlyRef(VAccess::READ)};
            postp->addStmtsp(ifp);

            UASSERT_OBJ(m_activep, nodep, "No active to handle FireEvent");
            AstSenTree* senTreep = m_activep->sentreep();
            AstActive* activep = nullptr;
            if (m_inSuspendableOrFork && (senTreep->hasInitial() || senTreep->hasClocked())) {
                // Fire when the NBAs of an initial block are committed, on the initial NBA
                // trigger (see visit(AstNodeProcedure*)), clearing the flag like
                // Scheme::FlagUnique
                senTreep = new AstSenTree{
                    flp, senTreep->hasClocked() ? senTreep->sensesp()->cloneTree(true) : nullptr};
                m_nbaEventSenTreeps.push_back(senTreep);
                m_needsInitialTrigger = true;
                dlyvscp->varp()->setIgnorePostWrite();
                ifp->addThensp(new AstAssign{flp, dlyRef(VAccess::WRITE),
                                             new AstConst{flp, AstConst::BitFalse{}}});
                activep = new AstActive{flp, "nba-event", senTreep};
                activep->senTreeStorep(senTreep);
            } else {
                activep = new AstActive{flp, "nba-event", senTreep};
                AstAlwaysPre* const prep = new AstAlwaysPre{flp};
                prep->addStmtsp(new AstAssign{flp, dlyRef(VAccess::WRITE),
                                              new AstConst{flp, AstConst::BitFalse{}}});
                activep->addStmtsp(prep);
            }
            ifp->addThensp(newp);
            m_activep->addNextHere(activep);
            activep->addStmtsp(postp);

            newp = new AstAssign{flp, dlyRef(VAccess::WRITE),
                                 new AstConst{flp, AstConst::BitTrue{}}};
        }
        nodep->replaceWith(newp);
        VL_DO_DANGLING(nodep->deleteTree(), nodep);
    }
    void visit(AstAssignDly* nodep) override {
        // Prevent double processing due to AstExprStmt being moved before this node
        if (nodep->user1SetOnce()) return;

        if (m_cfuncp && !m_deferNbas) {
            nodep->v3warn(E_NOTIMING,
                          "Delayed assignment in a non-inlined function/task requires --timing");
            return;
        }
        UASSERT_OBJ(m_cfuncp || m_procp, nodep, "Delayed assignment not under process");
        UASSERT_OBJ(m_cfuncp || m_activep, nodep, "<= not under sensitivity block");
        UASSERT_OBJ(m_scopep, nodep, "<= not under scope");
        UASSERT_OBJ(m_inSuspendableOrFork || m_activep->hasClocked(), nodep,
                    "<= assignment in non-clocked block, should have been converted in V3Active");

        // Without --timing, the NBAs of an initial block are committed on the initial NBA trigger
        if (!m_deferNbas) m_needsInitialTrigger = true;

        // Record scope of this NBA
        nodep->user2p(m_scopep);

        // Grab the reference to the target of the NBA, also lift ExprStmt statements on the LHS
        VL_RESTORER(m_currNbaLhsRefp);
        UASSERT_OBJ(!m_currNbaLhsRefp, nodep, "NBAs should not nest");
        nodep->lhsp()->foreach([&](AstNode* currp) {
            // cppcheck-suppress constVariablePointer
            if (AstExprStmt* const exprp = VN_CAST(currp, ExprStmt)) {
                // Move statements before the NBA
                nodep->addHereThisAsNext(exprp->stmtsp()->unlinkFrBackWithNext());
                // Replace with result
                currp->replaceWith(exprp->resultp()->unlinkFrBack());
                // Get rid of the AstExprStmt
                VL_DO_DANGLING2(pushDeletep(currp), currp, exprp);
            } else if (AstVarRef* const refp = VN_CAST(currp, VarRef)) {
                // Ignore reads (e.g.: '_[*here*] <= _')
                if (refp->access().isReadOnly()) return;
                // A RW ref on the LHS (e.g.: '_[preInc(*here*)] <= _') is asking for trouble at
                // this point. These should be lowered in an earlier pass into sequenced
                // temporaries.
                UASSERT_OBJ(!refp->access().isRW(), refp, "RW ref on LHS of NBA");
                // Multiple target variables
                // (e.g.: '{*here*, *and here*} <= _',or '*here*[*and here* = _] <= _').
                // These should be lowered in an earlier pass into sequenced statements.
                UASSERT_OBJ(!m_currNbaLhsRefp, refp, "Multiple Write refs on LHS of NBA");
                // Hold on to it
                m_currNbaLhsRefp = refp;
            }
        });
        // An update of a member reached through a handle, or of a non-static class property,
        // updates no statically known variable in a scope to choose a scheme for, so defer it on
        // its own
        if (const AstVar* const memberp = updatedMember(nodep->lhsp())) {
            if (!m_deferNbas) {
                nodep->v3warn(E_NOTIMING,
                              "Delayed assignment through a class or interface handle requires "
                              "--timing");
                return;
            }
            m_memberVarps.insert(memberp);
            noteDeferredHere();
            deferNba(nodep, memberp, m_cfuncp != nullptr);
            return;
        }
        // The target variable of the NBA (there can only be one per NBA at this point)
        AstVarScope* const vscp = m_currNbaLhsRefp->varScopep();
        // A function of an interface might be called through a virtual interface, and so update
        // the member of any instance, like an NBA through a handle
        if (m_cfuncp && VN_IS(m_scopep->modp(), Iface)) m_memberVarps.insert(vscp->varp());
        // Record it on first encounter
        VarScopeInfo& vscpInfo = m_vscpInfo(vscp);
        if (!vscpInfo.m_firstNbaRefp) m_vscps.emplace_back(vscp);
        // The first NBA in a process, for MULTIDRIVEN. Those in functions are not checked, as a
        // function has no clocking of its own.
        if (!vscpInfo.m_fistActivep) {
            vscpInfo.m_firstNbaRefp = m_currNbaLhsRefp;
            vscpInfo.m_fistActivep = m_activep;
        }
        // Note usage context
        vscpInfo.m_whole |= VN_IS(nodep->lhsp(), VarRef);
        vscpInfo.m_partial |= VN_IS(nodep->lhsp(), Sel);
        vscpInfo.m_inLoop |= m_inLoop;
        // An NBA with a delay is committed in the NBA region of another time slot
        vscpInfo.m_inSuspOrFork |= m_inSuspendableOrFork || nodep->timingControlp();
        // Sensitivity might be non-clocked, in a suspendable process, or be of the callers of a
        // function, which are handled elsewhere
        if (m_activep && m_activep->sentreep()->hasClocked()) {
            if (vscpInfo.m_fistActivep != m_activep) {
                AstVar* const varp = vscp->varp();
                if (!varp->user1SetOnce()
                    && !varp->fileline()->warnIsOff(V3ErrorCode::MULTIDRIVEN)) {
                    varp->v3warn(MULTIDRIVEN,
                                 "Signal has multiple driving blocks with different clocking: "
                                     << varp->prettyNameQ() << '\n'
                                     << vscpInfo.m_firstNbaRefp->warnOther()
                                     << "... Location of first driving block\n"
                                     << vscpInfo.m_firstNbaRefp->warnContextSecondary()
                                     << m_currNbaLhsRefp->warnOther()
                                     << "... Location of other driving block\n"
                                     << m_currNbaLhsRefp->warnContextPrimary() << '\n');
                }
            }
            // Add this sensitivity to the variable
            vscpInfo.addSensitivity(m_activep->sentreep());
        }

        // Record the NBA for later processing
        m_nbas.emplace_back();
        NBA& nba = m_nbas.back();
        nba.nodep = nodep;
        nba.vscp = vscp;
        nba.inFunc = m_cfuncp != nullptr;
        if (m_cfuncp) m_deferringFuncps.insert(m_cfuncp);

        // Record write reference
        recordWriteRef(m_currNbaLhsRefp, true);

        iterateChildren(nodep);
    }
    void visit(AstVarRef* nodep) override {
        // Already checked the NBA LHS ref, ignore here
        if (nodep == m_currNbaLhsRefp) return;
        // Only care about write refs
        if (!nodep->access().isWriteOrRW()) return;
        // Record write reference
        recordWriteRef(nodep, false);
    }
    void visit(AstLoop* nodep) override {
        VL_RESTORER(m_inLoop);
        m_inLoop = true;
        iterateChildren(nodep);
    }
    void visit(AstCFunc* nodep) override {
        VL_RESTORER(m_cfuncp);
        VL_RESTORER(m_inSuspendableOrFork);
        m_cfuncp = nodep;
        // A function can be called from anywhere, so its NBAs are deferred
        m_inSuspendableOrFork = true;
        iterateChildren(nodep);
    }
    void visit(AstNodeCCall* nodep) override {
        m_callSites.push_back(
            {nodep, m_cfuncp, m_activep, !m_inNonCombLogic && !m_ignoreBlkAndNBlk});
        iterateChildren(nodep);
    }

    // Pre/Post logic are created here and their content need no further changes, so ignore.
    void visit(AstAlwaysPre*) override {}
    void visit(AstAlwaysPost*) override {}

    //--------------------
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit DelayedVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~DelayedVisitor() override {
        V3Stats::addStat("NBA, variables using ShadowVar scheme", m_nSchemeShadowVar);
        V3Stats::addStat("NBA, variables using ShadowVarMasked scheme", m_nSchemeShadowVarMasked);
        V3Stats::addStat("NBA, variables using FlagShared scheme", m_nSchemeFlagShared);
        V3Stats::addStat("NBA, variables using FlagUnique scheme", m_nSchemeFlagUnique);
        V3Stats::addStat("NBA, variables using ValueQueueWhole scheme", m_nSchemeValueQueuesWhole);
        V3Stats::addStat("NBA, variables using ValueQueuePartial scheme",
                         m_nSchemeValueQueuesPartial);
        V3Stats::addStat("NBA, variables using Generic scheme", m_nSchemeGeneric);
        V3Stats::addStat("Optimizations, NBA flags shared", m_nSharedSetFlags);
        V3Stats::addStat("Procedures needing initial NBA trigger", m_nInitialNBA);
    }
};

//######################################################################
// Delayed class functions

void V3Delayed::delayedAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { DelayedVisitor{nodep}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("delayed", 0, dumpTreeEitherLevel() >= 3);
}
