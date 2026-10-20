// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Decouple the logic only needed by the run time model descriptors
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
// V3RtmdDecouple's Transformations:
//
// Finds the logic that only computes values read by the run time model
// descriptors, so it does not run when nothing reads the descriptors.
//
// Builds a bipartite graph: always block -> the variables it writes -> the
// always blocks reading them. The 'pre' and 'post' blocks of non-blocking
// assignments (from V3Delayed) count as always blocks, so registers are seen
// through their commits. Then marks the following, and all logic they
// depend on:
//  - Needed by the simulation: always blocks with effects other than writing
//    variables (e.g. $display), and variables visible outside the model or
//    read by anything other than an always block.
//  - Needed by the descriptors: the variables the descriptors read.
//  - Holding state: always blocks holding state between evaluations, as they
//    are not purely combinational, or read a variable they also write.
//
// An always block needed by the descriptors, but not by the simulation:
//  - If it holds state, or feeds a block holding state, its body only runs
//    when tracing might be used, keeping that state up to date for when the
//    descriptors are read.
//  - Otherwise it is moved under an AstActive of its own, flagged with
//    AstActive::rtmdOnlyComb, to only run when the descriptors are read.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Graph.h"
#include "V3Rtmd.h"
#include "V3Stats.h"

#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Decouples the logic only computing values read through the RTMD

class RtmdDecoupleVarVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(RtmdDecoupleVarVertex, V3GraphVertex)
    AstVarScope* const m_vscp;  // The variable

public:
    RtmdDecoupleVarVertex(V3Graph* graphp, AstVarScope* vscp)
        : V3GraphVertex{graphp}
        , m_vscp{vscp} {}
    std::string name() const override VL_MT_STABLE { return m_vscp->name(); }
};

class RtmdDecoupleProcVertex final : public V3GraphVertex {
    VL_RTTI_IMPL(RtmdDecoupleProcVertex, V3GraphVertex)
    AstNodeProcedure* const m_procp;  // The logic
    AstActive* const m_activep;  // The AstActive holding the logic

public:
    RtmdDecoupleProcVertex(V3Graph* graphp, AstNodeProcedure* procp, AstActive* activep)
        : V3GraphVertex{graphp}
        , m_procp{procp}
        , m_activep{activep} {}
    std::string name() const override VL_MT_STABLE { return cvtToHex(m_procp); }
    AstNodeProcedure* procp() const { return m_procp; }
    AstActive* activep() const { return m_activep; }
};

class RtmdDecoupleVisitor final : public VNVisitorConst {
    // NODE STATE
    //  AstVarScope::user1p()  -> RtmdDecoupleVarVertex*, vertex of the variable
    //  AstActive::user1p()    -> AstActive*, holding its combinational logic only for the RTMD
    const VNUser1InUse m_user1InUse;

    // Vertex flags, in V3GraphVertex::user()
    enum : uint32_t {
        NEEDED_SIM = 1 << 0,  // Needed by the simulation
        NEEDED_RTMD = 1 << 1,  // Needed by the descriptors
        FEEDS_STATE = 1 << 2,  // Feeds logic holding state
    };

    // STATE
    V3Graph m_graph;  // The bipartite dependency graph
    RtmdDecoupleProcVertex* m_procVtxp = nullptr;  // Vertex of the always block being visited
    VDouble0 m_statRtmdOnlySeq;  // Statistic tracking
    VDouble0 m_statRtmdOnlyComb;  // Statistic tracking

    // METHODS
    RtmdDecoupleVarVertex* varVertex(AstVarScope* vscp) {
        if (!vscp->user1p()) {
            RtmdDecoupleVarVertex* const vtxp = new RtmdDecoupleVarVertex{&m_graph, vscp};
            // Variables visible outside the model are always needed
            const AstVar* const varp = vscp->varp();
            if (varp->isPrimaryIO() || varp->isSigPublic() || varp->sensIfacep()
                || varp->isVirtIface()) {
                vtxp->user(NEEDED_SIM);
            }
            vscp->user1p(vtxp);
        }
        return vscp->user1u().to<RtmdDecoupleVarVertex*>();
    }

    // Whether the logic vertex reads a variable it also writes
    static bool readsOwnWrite(const V3GraphVertex& logicVtx) {
        for (const V3GraphEdge& writeEdge : logicVtx.outEdges()) {
            for (const V3GraphEdge& readEdge : writeEdge.top()->outEdges()) {
                if (readEdge.top() == &logicVtx) return true;
            }
        }
        return false;
    }

    // Set 'flag' on every vertex a vertex with it depends on
    void propagate(uint32_t flag) {
        std::vector<V3GraphVertex*> stack;
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            if (vtx.user() & flag) stack.push_back(&vtx);
        }
        while (!stack.empty()) {
            V3GraphVertex* const vtxp = stack.back();
            stack.pop_back();
            for (V3GraphEdge& edge : vtxp->inEdges()) {
                V3GraphVertex* const fromp = edge.fromp();
                if (fromp->user() & flag) continue;
                fromp->user(fromp->user() | flag);
                stack.push_back(fromp);
            }
        }
    }

    // VISITORS
    void visit(AstActive* nodep) override {
        for (AstNodeProcedure* const procp : nodep->procspList()) {
            UASSERT_OBJ(!m_procVtxp, nodep, "Should not nest");
            VL_RESTORER(m_procVtxp);
            if (VN_IS(procp, Always) || VN_IS(procp, AlwaysPre) || VN_IS(procp, AlwaysPost)) {
                m_procVtxp = new RtmdDecoupleProcVertex{&m_graph, procp, nodep};
                // A process has effects other than writing variables
                if (procp->isSuspendable() || procp->needsVlProcess()) {
                    m_procVtxp->user(NEEDED_SIM);
                }
                // Mark non-combinational logic
                const AstAlways* const alwaysp = VN_CAST(procp, Always);
                if (!nodep->sentreep()->hasCombo()
                    || (alwaysp && alwaysp->keyword() == VAlwaysKwd::ALWAYS_LATCH)) {
                    m_procVtxp->user(m_procVtxp->user() | FEEDS_STATE);
                }
            }
            iterateConst(procp);
        }
    }
    void visit(AstVarRef* nodep) override {
        RtmdDecoupleVarVertex* const varVtxp = varVertex(nodep->varScopep());
        if (m_procVtxp) {
            if (nodep->access().isWriteOrRW()) new V3GraphEdge{&m_graph, m_procVtxp, varVtxp, 1};
            if (nodep->access().isReadOrRW()) new V3GraphEdge{&m_graph, varVtxp, m_procVtxp, 1};
        } else if (nodep->access().isReadOrRW()) {
            // Read by something other than an always block
            varVtxp->user(varVtxp->user() | NEEDED_SIM);
        }
    }
    void visit(AstRtmdVar* nodep) override {
        if (AstVarRef* const refp = nodep->refp()) {
            RtmdDecoupleVarVertex* const varVtxp = varVertex(refp->varScopep());
            varVtxp->user(varVtxp->user() | NEEDED_RTMD);
        }
    }
    void visit(AstNode* nodep) override {
        // An always block with effects other than writing variables is needed by the simulation
        if (m_procVtxp && (!nodep->isPure() || nodep->isOutputter())) {
            m_procVtxp->user(m_procVtxp->user() | NEEDED_SIM);
        }
        iterateChildrenConst(nodep);
    }

    // CONSTRUCTORS
    explicit RtmdDecoupleVisitor(AstNetlist* netlistp) {
        // Nothing to do if no RTMD is built
        if (!netlistp->topScopep()->rtmdp()) return;
        // Build the graph
        iterateConst(netlistp);
        // Logic reading a variable it also writes might be stateful
        for (V3GraphVertex& vtx : m_graph.vertices()) {
            if (!vtx.is<RtmdDecoupleProcVertex>()) continue;
            if (readsOwnWrite(vtx)) vtx.user(vtx.user() | FEEDS_STATE);
        }
        // Propagate the flags
        propagate(NEEDED_SIM);
        propagate(NEEDED_RTMD);
        propagate(FEEDS_STATE);
        if (dumpGraphLevel() >= 6) m_graph.dumpDotFilePrefixed("rtmd_decouple");

        for (V3GraphVertex& vtx : m_graph.vertices()) {
            RtmdDecoupleProcVertex* const logicVtxp = vtx.cast<RtmdDecoupleProcVertex>();
            if (!logicVtxp) continue;
            if ((vtx.user() & (NEEDED_SIM | NEEDED_RTMD)) != NEEDED_RTMD) continue;
            // This logic computes (transitively) values only read through the RTMD
            AstNodeProcedure* const procp = logicVtxp->procp();
            // If it feeds some simulation state only read through the RTMD, it must be scheduled
            // with the rest of the logic, but need not be evaluated unless accessed at runtime.
            if (vtx.user() & FEEDS_STATE) {
                ++m_statRtmdOnlySeq;
                if (procp->stmtsp()) {
                    FileLine* const flp = procp->fileline();
                    AstCExpr* const condp = new AstCExpr{
                        flp, AstCExpr::Pure{}, "vlSymsp->_vm_contextp__->calcUnusedSigs()", 1};
                    procp->addStmtsp(
                        new AstIf{flp, condp, procp->stmtsp()->unlinkFrBackWithNext()});
                }
                continue;
            }
            // Pure combinational logic (outputs are fully defined by inputs),
            // can be evaluated on demand
            ++m_statRtmdOnlyComb;
            // Move it under an AstActive of its own, scheduled in the 'rtmd_comb' region
            AstActive* const activep = logicVtxp->activep();
            if (!activep->user1p()) {
                AstActive* const rtmdActivep
                    = new AstActive{activep->fileline(), activep->name(), activep->sentreep()};
                rtmdActivep->rtmdOnlyComb(true);
                activep->addNextHere(rtmdActivep);
                activep->user1p(rtmdActivep);
            }
            VN_AS(activep->user1p(), Active)->addProcsp(procp->unlinkFrBack());
            // Drop empty AstActives
            if (!activep->procsp()) VL_DO_DANGLING(activep->unlinkFrBack()->deleteTree(), activep);
        }

        V3Stats::addStat("Rtmd, logic only for descriptors, sequential", m_statRtmdOnlySeq);
        V3Stats::addStat("Rtmd, logic only for descriptors, combinational", m_statRtmdOnlyComb);
    }

public:
    static void apply(AstNetlist* netlistp) { RtmdDecoupleVisitor{netlistp}; }
};

void V3Rtmd::decoupleAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    RtmdDecoupleVisitor::apply(nodep);
    V3Global::dumpCheckGlobalTree("rtmddecouple", 0, dumpTreeEitherLevel() >= 3);
}
