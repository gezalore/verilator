// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: CFG liveness analysis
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
//
// Classical data flow analysis computing live variables input to a CFG
// https://en.wikipedia.org/wiki/Live-variable_analysis
//
// Liveness is computed for each bit of a variable. Every variable has a
// linear bit space: a packed type is its bits, an unpacked array is its
// elements in order, and an unpacked structure is its members in order. Any
// other type is a single opaque unit. A read makes live the bits it might
// read, and an assignment kills the bits it definitely writes. So a select
// with a constant index is precise, and one with a variable index reads the
// whole of what it selects from, but writes nothing definitely.
//
//*************************************************************************

#include "config_build.h"
#include "verilatedos.h"

#include "V3Ast.h"
#include "V3Cfg.h"

#include <algorithm>
#include <functional>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

namespace {

//######################################################################
// Set of bits of a variable

class CfgBits final {
    // Sorted, disjoint, and non-adjacent [lo, hi) intervals
    std::vector<std::pair<uint64_t, uint64_t>> m_intervals;

public:
    CfgBits() = default;
    CfgBits(uint64_t lo, uint64_t hi) {
        if (lo < hi) m_intervals.emplace_back(lo, hi);
    }

    bool empty() const { return m_intervals.empty(); }
    bool operator==(const CfgBits& that) const { return m_intervals == that.m_intervals; }

    // Add the given bits
    void add(const CfgBits& that) {
        std::vector<std::pair<uint64_t, uint64_t>> merged;
        merged.reserve(m_intervals.size() + that.m_intervals.size());
        std::merge(m_intervals.begin(), m_intervals.end(), that.m_intervals.begin(),
                   that.m_intervals.end(), std::back_inserter(merged));
        m_intervals.clear();
        for (const std::pair<uint64_t, uint64_t>& interval : merged) {
            if (!m_intervals.empty() && interval.first <= m_intervals.back().second) {
                m_intervals.back().second = std::max(m_intervals.back().second, interval.second);
            } else {
                m_intervals.push_back(interval);
            }
        }
    }

    // Remove the given bits
    void remove(const CfgBits& that) {
        std::vector<std::pair<uint64_t, uint64_t>> result;
        auto thatIt = that.m_intervals.begin();
        for (const std::pair<uint64_t, uint64_t>& interval : m_intervals) {
            uint64_t lo = interval.first;
            const uint64_t hi = interval.second;
            // Skip removed intervals wholly below this one
            while (thatIt != that.m_intervals.end() && thatIt->second <= lo) ++thatIt;
            // Keep the parts not covered by removed intervals
            for (auto it = thatIt; lo < hi && it != that.m_intervals.end() && it->first < hi;
                 ++it) {
                if (it->first > lo) result.emplace_back(lo, it->first);
                lo = std::max(lo, it->second);
            }
            if (lo < hi) result.emplace_back(lo, hi);
        }
        m_intervals = std::move(result);
    }
};

//######################################################################
// Bits of a variable an expression refers to

struct CfgLocation final {
    AstVarRef* m_refp = nullptr;  // The variable reference, nullptr if not a variable
    uint64_t m_lo = 0;  // Lowest bit
    uint64_t m_hi = 0;  // One past the highest bit
    bool m_exact = true;  // Exactly these bits, or a part of them unknown at compile time
};

// The bit spaces of data types, cached
class CfgBitSpaces final {
    // Number of bits in the bit space of each data type
    std::unordered_map<const AstNodeDType*, uint64_t> m_sizes;
    // Offset and number of bits of each member of each unpacked structure
    std::unordered_map<const AstStructDType*,
                       std::unordered_map<std::string, std::pair<uint64_t, uint64_t>>>
        m_members;

public:
    // Number of bits in the bit space of the given data type
    uint64_t size(const AstNodeDType* dtypep) {
        dtypep = dtypep->skipRefp();
        const auto it = m_sizes.find(dtypep);
        if (it != m_sizes.end()) return it->second;
        uint64_t result = 1;
        const AstStructDType* const sdtypep = VN_CAST(dtypep, StructDType);
        if (const AstUnpackArrayDType* const adtypep = VN_CAST(dtypep, UnpackArrayDType)) {
            result = adtypep->elementsConst() * size(adtypep->subDTypep());
        } else if (sdtypep && !sdtypep->packed()) {
            std::unordered_map<std::string, std::pair<uint64_t, uint64_t>>& members
                = m_members[sdtypep];
            result = 0;
            for (const AstMemberDType* const memberp : sdtypep->memberspList()) {
                const uint64_t memberSize = size(memberp->subDTypep());
                members.emplace(memberp->name(), std::make_pair(result, memberSize));
                result += memberSize;
            }
        } else if (dtypep->isIntegralOrPacked()) {
            result = std::max(dtypep->width(), 1);
        }
        m_sizes.emplace(dtypep, result);
        return result;
    }

    // The bits the given expression refers to
    CfgLocation locate(AstNodeExpr* nodep) {
        if (AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
            return {refp, 0, size(refp->varScopep()->dtypep()), true};
        }
        if (AstSel* const selp = VN_CAST(nodep, Sel)) {
            CfgLocation loc = locate(selp->fromp());
            if (!loc.m_refp || !loc.m_exact) return loc;
            const AstConst* const lsbp = VN_CAST(selp->lsbp(), Const);
            const uint64_t width = selp->widthConst();
            if (lsbp && lsbp->num().fitsInUInt()
                && lsbp->num().toUInt() + width <= loc.m_hi - loc.m_lo) {
                loc.m_lo += lsbp->num().toUInt();
                loc.m_hi = loc.m_lo + width;
            } else {
                loc.m_exact = false;
            }
            return loc;
        }
        if (AstArraySel* const aselp = VN_CAST(nodep, ArraySel)) {
            CfgLocation loc = locate(aselp->fromp());
            if (!loc.m_refp || !loc.m_exact) return loc;
            const AstUnpackArrayDType* const adtypep
                = VN_CAST(aselp->fromp()->dtypep()->skipRefp(), UnpackArrayDType);
            const AstConst* const idxp = VN_CAST(aselp->bitp(), Const);
            if (adtypep && idxp && idxp->num().fitsInUInt()
                && idxp->num().toUInt() < static_cast<uint64_t>(adtypep->elementsConst())) {
                const uint64_t elementSize = size(adtypep->subDTypep());
                loc.m_lo += idxp->num().toUInt() * elementSize;
                loc.m_hi = loc.m_lo + elementSize;
            } else {
                loc.m_exact = false;
            }
            return loc;
        }
        if (AstStructSel* const sselp = VN_CAST(nodep, StructSel)) {
            CfgLocation loc = locate(sselp->fromp());
            if (!loc.m_refp || !loc.m_exact) return loc;
            loc.m_exact = false;
            const AstStructDType* const sdtypep
                = VN_CAST(sselp->fromp()->dtypep()->skipRefp(), StructDType);
            if (!sdtypep || sdtypep->packed()) return loc;
            size(sdtypep);  // Computes the members
            const auto& members = m_members[sdtypep];
            const auto it = members.find(sselp->name());
            if (it == members.end()) return loc;
            loc.m_lo += it->second.first;
            loc.m_hi = loc.m_lo + it->second.second;
            loc.m_exact = true;
            return loc;
        }
        return {};
    }
};

//######################################################################
// Visitor calling a function with the bits each variable reference under a node refers to

class CfgLiveVariablesRefVisitor final : public VNVisitorConst {
    CfgBitSpaces& m_bitSpaces;  // Bit spaces of the data types
    const std::function<void(const CfgLocation&)>& m_f;  // Function to call

    // The indices of the selects referring to a variable are read
    void iterateIndices(AstNodeExpr* nodep) {
        if (AstSel* const selp = VN_CAST(nodep, Sel)) {
            iterateConst(selp->lsbp());
            iterateIndices(selp->fromp());
        } else if (AstArraySel* const aselp = VN_CAST(nodep, ArraySel)) {
            iterateConst(aselp->bitp());
            iterateIndices(aselp->fromp());
        } else if (AstStructSel* const sselp = VN_CAST(nodep, StructSel)) {
            iterateIndices(sselp->fromp());
        }
    }

    // VISITORS
    void visit(AstNodeExpr* nodep) override {
        const CfgLocation loc = m_bitSpaces.locate(nodep);
        if (!loc.m_refp) {
            iterateChildrenConst(nodep);
            return;
        }
        m_f(loc);
        iterateIndices(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

public:
    CfgLiveVariablesRefVisitor(AstNode* nodep, CfgBitSpaces& bitSpaces,
                               const std::function<void(const CfgLocation&)>& f)
        : m_bitSpaces{bitSpaces}
        , m_f{f} {
        iterateConstNull(nodep);
    }
};

//######################################################################
// The liveness analysis

class CfgLiveVariables final : VNVisitorConst {
    // TYPES
    // Bits of some variables, without empty sets
    using VarBits = std::unordered_map<AstVarScope*, CfgBits>;

    // State associted with each basic block
    struct BlockState final {
        VarBits m_gen;  // Bits read in the block before being assigned in it
        VarBits m_kill;  // Bits assigned whenever the block executes
        VarBits m_liveIn;  // Bits live on entry to the block
        VarBits m_liveOut;  // Bits live on exit from the block
    };

    // STATE
    const CfgGraph& m_cfg;  // The CFG beign analysed
    // State for each block
    CfgBlockMap<BlockState> m_blockState{m_cfg.makeBlockMap<BlockState>()};
    BlockState* m_currp = nullptr;  // State of current block being analysed
    CfgBitSpaces m_bitSpaces;  // Bit spaces of the data types

    // METHODS

    // Bits live on entry to the CFG
    const VarBits& liveIn() const { return m_blockState[m_cfg.enter()].m_liveIn; }

    // Read bits are live, unless assigned earlier in the block
    void read(AstVarScope* vscp, CfgBits bits) {
        const auto it = m_currp->m_kill.find(vscp);
        if (it != m_currp->m_kill.end()) bits.remove(it->second);
        if (!bits.empty()) m_currp->m_gen[vscp].add(bits);
    }

    // Account for the reads under the given node
    void references(AstNode* nodep) {
        const std::function<void(const CfgLocation&)> f = [this](const CfgLocation& loc) {
            if (!loc.m_refp->access().isReadOrRW()) return;
            read(loc.m_refp->varScopep(), CfgBits{loc.m_lo, loc.m_hi});
        };
        CfgLiveVariablesRefVisitor{nodep, m_bitSpaces, f};
    }

    // Kill the bits the given assignment target definitely writes
    void assigned(AstNodeExpr* lhsp) {
        if (AstConcat* const catp = VN_CAST(lhsp, Concat)) {
            assigned(catp->lhsp());
            assigned(catp->rhsp());
            return;
        }
        const CfgLocation loc = m_bitSpaces.locate(lhsp);
        if (!loc.m_refp || !loc.m_exact) return;
        AstVarScope* const vscp = loc.m_refp->varScopep();
        // Writes of these do not count
        if (vscp->varp()->ignoreSchedWrite()) return;
        m_currp->m_kill[vscp].add(CfgBits{loc.m_lo, loc.m_hi});
    }

    // Kill what the given call definitely assigns
    void called(AstNodeExpr* exprp) {
        // Output arguments are assigned on return (IEEE 1800-2023 13.5.1)
        if (AstNodeCCall* const callp = VN_CAST(exprp, NodeCCall)) {
            for (AstNodeExpr* const argp : callp->argspList()) {
                const AstVarRef* const refp = VN_CAST(argp, VarRef);
                if (refp && refp->access().isWriteOnly()) assigned(argp);
            }
            return;
        }
        // Methods replacing the whole container
        if (AstCMethodHard* const methodp = VN_CAST(exprp, CMethodHard)) {
            switch (methodp->method()) {
            case VCMethod::ASSOC_CLEAR:
            case VCMethod::DYN_CLEAR:
            case VCMethod::DYN_RENEW:
            case VCMethod::DYN_RENEW_COPY: assigned(methodp->fromp()); break;
            default: break;
            }
        }
    }

    // Apply transfer function of block, return true if changed
    bool transfer(const CfgBlock& bb) {
        BlockState& state = m_blockState[bb];

        // liveIn = gen union (liveOut - kill)
        VarBits liveIn = state.m_gen;
        for (const auto& pair : state.m_liveOut) {
            CfgBits bits = pair.second;
            const auto it = state.m_kill.find(pair.first);
            if (it != state.m_kill.end()) bits.remove(it->second);
            if (!bits.empty()) liveIn[pair.first].add(bits);
        }
        if (liveIn == state.m_liveIn) return false;
        std::swap(liveIn, state.m_liveIn);
        return true;
    }

    // VISIT

    // Only statements are visited
    void visit(AstNode* nodep) override {
        nodep->v3fatalSrc("Non-statement node in CFG liveness: " << nodep->typeName());
    }

    // Every statement in a basic block is handled explicitly below
    void visit(AstNodeStmt* nodep) override {
        nodep->v3fatalSrc("Unhandled statement in CFG liveness: " << nodep->typeName());
    }

    // Assignments, reading before writing
    void visit(AstAssign* nodep) override {
        references(nodep);
        assigned(nodep->lhsp());
    }
    void visit(AstAssignW* nodep) override {
        references(nodep);
        assigned(nodep->lhsp());
    }

    // Calls, reading before assigning the outputs
    void visit(AstCAwait* nodep) override {
        references(nodep);
        called(nodep->exprp());
    }
    void visit(AstStmtExpr* nodep) override {
        references(nodep);
        called(nodep->exprp());
    }

    // Statements reading everything they reference, and definitely writing nothing
    void visit(AstAssignDly* nodep) override { references(nodep); }
    void visit(AstCStmt* nodep) override { references(nodep); }
    void visit(AstCStmtUser* nodep) override { references(nodep); }
    void visit(AstCoverInc* nodep) override { references(nodep); }
    void visit(AstDeferredAssertFlush* nodep) override { references(nodep); }
    void visit(AstDisableFork* nodep) override { references(nodep); }
    void visit(AstDisplay* nodep) override { references(nodep); }
    void visit(AstDumpCtl* nodep) override { references(nodep); }
    void visit(AstFClose* nodep) override { references(nodep); }
    void visit(AstFFlush* nodep) override { references(nodep); }
    void visit(AstFinish* nodep) override { references(nodep); }
    void visit(AstFinishFork* nodep) override { references(nodep); }
    void visit(AstFireEvent* nodep) override { references(nodep); }
    void visit(AstMonitorOff* nodep) override { references(nodep); }
    void visit(AstNodeReadWriteMem* nodep) override { references(nodep); }
    void visit(AstPrintTimeScale* nodep) override { references(nodep); }
    void visit(AstSFormat* nodep) override { references(nodep); }
    void visit(AstStackTraceT* nodep) override { references(nodep); }
    void visit(AstStop* nodep) override { references(nodep); }
    void visit(AstSystemT* nodep) override { references(nodep); }
    void visit(AstTimeFormat* nodep) override { references(nodep); }
    void visit(AstWaitFork* nodep) override { references(nodep); }

    // Forked processes read what is live on entry to them, and as they run concurrently with
    // this process, they assign nothing definitely
    void visit(AstFork* nodep) override {
        UASSERT_OBJ(!nodep->stmtsp(), nodep, "Fork statements should have been lifted");
        for (AstForkItem* const itemp : nodep->forkspList()) {
            const std::unique_ptr<CfgGraph> cfgp = CfgGraph::build(itemp->stmtsp());
            const CfgLiveVariables itemAnalysis{*cfgp};
            for (const auto& pair : itemAnalysis.liveIn()) read(pair.first, pair.second);
        }
    }

    // Only the condition check belongs to the terminated basic block
    void visit(AstIf* nodep) override { references(nodep->condp()); }
    void visit(AstLoopTest* nodep) override { references(nodep->condp()); }

    // Only the timing control belongs to the basic block, the statements under it follow it
    void visit(AstDelay* nodep) override {
        references(nodep->lhsp());
        references(nodep->rhsp());
        references(nodep->throughoutp());
    }
    void visit(AstEventControl* nodep) override {
        references(nodep->sentreep());
        references(nodep->countp());
    }
    void visit(AstWait* nodep) override { references(nodep->condp()); }

    // CONSTRUCTOR
    explicit CfgLiveVariables(const CfgGraph& cfg)
        : m_cfg{cfg} {
        // For each basic block, compute the gen and kill set via visit
        for (const V3GraphVertex& vtx : cfg.vertices()) {
            const CfgBlock& bb = static_cast<const CfgBlock&>(vtx);
            VL_RESTORER(m_currp);
            m_currp = &m_blockState[bb];
            for (AstNode* const stmtp : bb.stmtps()) iterateConst(stmtp);
        }

        // Perform the flow analysis. Blocks are stored in reverse post-order, so visiting them
        // backwards computes each block after its successors, unless there is a loop, in which
        // case repeat until nothing changes.
        const bool containsLoop = cfg.containsLoop();
        for (bool changed = true; changed;) {
            changed = false;
            for (const V3GraphVertex& vtx : vlstd::reverse_view(cfg.vertices())) {
                const CfgBlock& bb = static_cast<const CfgBlock&>(vtx);
                BlockState& state = m_blockState[bb];
                // Compute meet (liveOut = union liveIn of successors)
                bb.forEachSuccessor([&](const CfgBlock& succ) {
                    for (const auto& pair : m_blockState[succ].m_liveIn) {
                        state.m_liveOut[pair.first].add(pair.second);
                    }
                });
                // Apply transfer function of block
                if (transfer(bb)) changed = true;
            }
            if (!containsLoop) break;
        }
    }

public:
    static std::vector<AstVarScope*> apply(const CfgGraph& cfg) {
        CfgLiveVariables analysis{cfg};
        // Gather variables live in to the entry block
        std::vector<AstVarScope*> result;
        result.reserve(analysis.liveIn().size());
        for (const auto& pair : analysis.liveIn()) result.emplace_back(pair.first);
        // Sort for stability
        std::stable_sort(result.begin(), result.end(), [](AstVarScope* ap, AstVarScope* bp) {  //
            return ap->name() < bp->name();
        });
        return result;
    }
};

}  // namespace

std::vector<AstVarScope*> V3Cfg::liveVarScopes(const CfgGraph& cfg) {
    return CfgLiveVariables::apply(cfg);
}
