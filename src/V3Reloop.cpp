// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Recreate loops to help pack caches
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
// V3Reloop's Transformations:
//
// Each statement list in each CFunc:
//    Look for a run of statements that are identical apart from packed
//    constants of at most 32 bits, each of which advances by a constant stride
//    from one statement to the next:
//
//      STMT(ARRAYSEL(a, 5), ARRAYSEL(b, 7), CONST(3))
//      STMT(ARRAYSEL(a, 6), ARRAYSEL(b, 6), CONST(3))
//      STMT(ARRAYSEL(a, 7), ARRAYSEL(b, 5), CONST(3))
//      ->
//      Create __Vilp local variable
//      FOR(__Vilp = 0; __Vilp < 3; ++__Vilp)
//         STMT(ARRAYSEL(a, 5 + __Vilp), ARRAYSEL(b, 7 + -1 * __Vilp), CONST(3))
//
//    The same is done for runs of blocks of up to MAX_PERIOD statements, where
//    each block is a strided copy of the first, which becomes the loop body.
//
//    Statements still execute in their original order.
//
//    Loop invariant expressions of the loop body that are evaluated on every
//    iteration are computed once, into temporaries assigned before the loop.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Reloop.h"

#include "V3Stats.h"

#include <unordered_set>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Collects the constants of a statement that can be replaced with a
// loop variable, and checks whether the statement can be placed in a
// new loop. Also records the types of the nodes visited, or matches
// them against those recorded for another statement, stopping at the
// first difference.

class ReloopAnalysis final : public VNVisitorConst {
    // NODE STATE
    // AstLoop::user1()     -> bool. Loop is inside the statement
    const VNUser1InUse m_user1InUse;

    // STATE
    std::vector<AstConst*>& m_consts;  // Packed constants of at most 32 bits, in visit order
    std::vector<VNType>& m_types;  // Types of the nodes visited, in visit order
    const bool m_record;  // Record 'm_types', otherwise match against it
    size_t m_typeIdx = 0;  // Next entry of 'm_types' to match
    bool m_ok = true;  // Statement can be placed in a new loop, and matches 'm_types'

    // METHODS
    // Record or match the type of 'nodep'. Returns false if the walk should stop.
    bool enter(const AstNode* nodep) {
        if (!m_ok) return false;
        if (m_record) {
            m_types.push_back(nodep->type());
        } else if (m_typeIdx == m_types.size() || m_types[m_typeIdx++] != nodep->type()) {
            m_ok = false;
        }
        return m_ok;
    }

    // VISITORS
    void visit(AstConst* nodep) override {
        if (!enter(nodep)) return;
        if (nodep->width() > 32 || nodep->num().isOpaque()) return;
        if (!nodep->dtypep()->skipRefp()->isIntegralOrPacked()) return;
        if (nodep->num().isFourState()) return;
        m_consts.push_back(nodep);
    }
    void visit(AstStreamL* nodep) override {
        if (!enter(nodep)) return;
        iterateConst(nodep->lhsp());  // Slice size 'rhsp' is emitted as a literal
    }
    void visit(AstReplicate* nodep) override {
        if (!enter(nodep)) return;
        // The count 'countp' sets widthMin, which sameNode ignores, and is emitted as a literal
        iterateConst(nodep->srcp());
    }
    void visit(AstLoop* nodep) override {
        if (!enter(nodep)) return;
        nodep->user1(true);
        iterateChildrenConst(nodep);
    }
    void visit(AstLoopTest* nodep) override {
        if (!enter(nodep)) return;
        // Emitted as 'break', so a test of an enclosing loop would break out of the new loop
        if (!nodep->loopp()->user1()) {
            m_ok = false;
            return;
        }
        iterateChildrenConst(nodep);
    }
    void visit(AstTraceDecl*) override {
        // Pointed to by AstTraceInc, and sameNode ignores what it declares
        m_ok = false;
    }
    void visit(AstNode* nodep) override {
        if (enter(nodep)) iterateChildrenConst(nodep);
    }

    // CONSTRUCTORS
    ReloopAnalysis(AstNode* nodep, std::vector<AstConst*>& consts, std::vector<VNType>& types,
                   bool record)
        : m_consts{consts}
        , m_types{types}
        , m_record{record} {
        m_consts.clear();
        if (m_record) m_types.clear();
        iterateConst(nodep);
        if (!m_record && m_typeIdx != m_types.size()) m_ok = false;
    }

public:
    // Fill 'consts' with the replaceable constants of 'nodep', and 'types' with the types of its
    // nodes. Returns true if 'nodep' can be placed in a new loop.
    static bool gather(AstNode* nodep, std::vector<AstConst*>& consts,
                       std::vector<VNType>& types) {
        return ReloopAnalysis{nodep, consts, types, true}.m_ok;
    }
    // Fill 'consts' with the replaceable constants of 'nodep'. Returns true if 'nodep' can be
    // placed in a new loop, and the types of its nodes are 'types'.
    static bool match(AstNode* nodep, std::vector<AstConst*>& consts, std::vector<VNType>& types) {
        return ReloopAnalysis{nodep, consts, types, false}.m_ok;
    }
};

//######################################################################
// Collects the maximal loop invariant subexpressions of an expression that are
// evaluated whenever the expression is, and are worth computing into a temporary.

class ReloopInvariants final : public VNVisitorConst {
    // STATE
    const std::unordered_set<const AstVar*>& m_writtenVars;  // Variables written in the loop
    std::vector<AstNodeExpr*>& m_exprps;  // Invariant subexpressions found
    bool m_always = true;  // Current expression is evaluated whenever the root is
    bool m_invariant = true;  // Current expression is loop invariant

    // METHODS
    // Iterate the operands of 'nodep' with 'iterateOperands', then record 'nodep' in place of
    // its operands if it is invariant
    template <typename T_Iterate>
    void visitExpr(AstNodeExpr* nodep, T_Iterate&& iterateOperands) {
        const size_t mark = m_exprps.size();
        bool invariant;
        {
            VL_RESTORER(m_invariant);
            m_invariant = true;
            iterateOperands();
            // Pure, and the same value each time it is evaluated (unlike e.g. $random)
            invariant = m_invariant && nodep->isPure() && nodep->isPredictOptimizable();
        }
        if (!invariant) {
            m_invariant = false;
            return;
        }
        if (!m_always || !nodep->dtypep()->skipRefp()->isIntegralOrPacked()) return;
        m_exprps.resize(mark);
        m_exprps.push_back(nodep);
    }
    // Iterate 'lhsp' always, and 'rhsp' only when 'lhsp' says so
    void visitShortCircuit(AstNodeBiop* nodep) {
        visitExpr(nodep, [&]() {
            iterateConst(nodep->lhsp());
            VL_RESTORER(m_always);
            m_always = false;
            iterateConst(nodep->rhsp());
        });
    }

    // VISITORS
    void visit(AstConst*) override {}
    void visit(AstVarRef* nodep) override {
        if (m_writtenVars.count(nodep->varp())) m_invariant = false;
    }
    void visit(AstCond* nodep) override {
        visitExpr(nodep, [&]() {
            iterateConst(nodep->condp());
            VL_RESTORER(m_always);
            m_always = false;
            iterateConst(nodep->thenp());
            iterateConst(nodep->elsep());
        });
    }
    void visit(AstLogAnd* nodep) override { visitShortCircuit(nodep); }
    void visit(AstLogOr* nodep) override { visitShortCircuit(nodep); }
    void visit(AstLogIf* nodep) override { visitShortCircuit(nodep); }
    void visit(AstNodeExpr* nodep) override {
        visitExpr(nodep, [&]() { iterateChildrenConst(nodep); });
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

    // CONSTRUCTORS
    ReloopInvariants(AstNodeExpr* nodep, const std::unordered_set<const AstVar*>& writtenVars,
                     std::vector<AstNodeExpr*>& exprps)
        : m_writtenVars{writtenVars}
        , m_exprps{exprps} {
        iterateConst(nodep);
    }

public:
    // Append to 'exprps' the invariant subexpressions of 'nodep', given 'writtenVars'
    static void collect(AstNodeExpr* nodep, const std::unordered_set<const AstVar*>& writtenVars,
                        std::vector<AstNodeExpr*>& exprps) {
        ReloopInvariants{nodep, writtenVars, exprps};
    }
};

//######################################################################

class ReloopVisitor final : public VNVisitor {
    // STATE
    const uint32_t m_limit = static_cast<uint32_t>(v3Global.opt.reloopLimit());  // Min run length
    AstCFunc* m_cfuncp = nullptr;  // Current function
    uint32_t m_nTemps = 0;  // Number of loop variables created in current function
    // TYPES
    // A statement of the first iteration, which becomes the loop body
    struct BodyStmt final {
        AstNodeStmt* m_stmtp = nullptr;  // The statement
        std::vector<AstConst*> m_consts;  // Its replaceable constants
        std::vector<VNType> m_types;  // Types of its nodes
        std::vector<uint32_t> m_deltas;  // Per iteration advance of 'm_consts'
    };
    // Most statements in the body of a loop
    static constexpr uint32_t MAX_PERIOD = 32;

    // Members to avoid reallocation
    std::vector<AstNodeStmt*> m_stmtps;  // Statements from the start of the run, in order
    std::vector<BodyStmt> m_body;  // Statements of the first iteration
    std::vector<AstConst*> m_consts;  // Replaceable constants of the statement compared
    VDouble0 m_statReloops;  // Statistic tracking
    VDouble0 m_statReItems;  // Statistic tracking
    VDouble0 m_statHoisted;  // Statistic tracking

    // METHODS

    // True if 'nodep' is 'body' with its constants advanced by its deltas * 'n'. Arithmetic is
    // modulo 2^32, the same as in the loop body replacing them.
    bool isStridedCopy(BodyStmt& body, AstNodeStmt* nodep, uint32_t n) {
        if (!ReloopAnalysis::match(nodep, m_consts, body.m_types)) return false;
        if (m_consts.size() != body.m_consts.size()) return false;
        // Check if the constants are strided as expected
        for (size_t i = 0; i < m_consts.size(); ++i) {
            if (m_consts[i]->toUInt() != body.m_consts[i]->toUInt() + body.m_deltas[i] * n) {
                return false;
            }
        }
        // Structurally identical apart from the constants. Compare in place with the constants
        // temporarily set to those of 'body', then restore them to 'first + delta * n'.
        for (size_t i = 0; i < m_consts.size(); ++i) {
            m_consts[i]->num().setLong(body.m_consts[i]->toUInt());
        }
        const bool same = nodep->sameTree(body.m_stmtp);
        for (size_t i = 0; i < m_consts.size(); ++i) {
            m_consts[i]->num().setLong(body.m_consts[i]->toUInt() + body.m_deltas[i] * n);
        }
        return same;
    }

    // Next statement after 'stmtp', skipping comments, or nullptr if none
    static AstNodeStmt* nextStmt(AstNodeStmt* stmtp) {
        AstNode* nextp = stmtp->nextp();
        while (VN_IS(nextp, Comment)) nextp = nextp->nextp();
        return VN_CAST(nextp, NodeStmt);
    }

    // Statement 'i' from the start of the run, ignoring comments, or nullptr if none
    AstNodeStmt* stmt(size_t i) {
        while (m_stmtps.size() <= i) {
            AstNodeStmt* const nextp = nextStmt(m_stmtps.back());
            if (!nextp) return nullptr;
            m_stmtps.push_back(nextp);
        }
        return m_stmtps[i];
    }

    // Number of iterations of the run of blocks of 'period' statements from the start of the run,
    // each a strided copy of the first. Sets the deltas of the first 'period' of 'm_body'.
    uint32_t runLength(uint32_t period) {
        // Calculate the per iteration advance of the constants
        for (uint32_t k = 0; k < period; ++k) {
            BodyStmt& body = m_body[k];
            AstNodeStmt* const secondp = stmt(period + k);
            if (!secondp || !ReloopAnalysis::match(secondp, m_consts, body.m_types)) return 1;
            if (m_consts.size() != body.m_consts.size()) return 1;
            body.m_deltas.clear();
            for (size_t i = 0; i < m_consts.size(); ++i) {
                body.m_deltas.push_back(m_consts[i]->toUInt() - body.m_consts[i]->toUInt());
            }
        }
        // Count the number of blocks that are strided copies of the first
        for (uint32_t n = 1;; ++n) {
            for (uint32_t k = 0; k < period; ++k) {
                AstNodeStmt* const stmtp = stmt(n * period + k);
                if (!stmtp || !isStridedCopy(m_body[k], stmtp, n)) return n;
            }
        }
    }

    // Replace the constants of 'body' with 'first + delta * itp'. On every iteration this equals
    // the replaced constant, as checked by 'isStridedCopy', so needs no masking.
    void replaceConsts(const BodyStmt& body, AstVar* itp) {
        for (size_t i = 0; i < body.m_consts.size(); ++i) {
            const uint32_t delta = body.m_deltas[i];
            if (!delta) continue;
            AstConst* const constp = body.m_consts[i];
            FileLine* const flp = constp->fileline();
            AstNodeExpr* valuep = new AstVarRef{flp, itp, VAccess::READ};
            if (delta != 1) valuep = new AstMul{flp, new AstConst{flp, delta}, valuep};
            if (!constp->isZero()) {
                valuep = new AstAdd{flp, new AstConst{flp, constp->toUInt()}, valuep};
            }
            valuep->dtypeFrom(constp);
            constp->replaceWith(valuep);
            VL_DO_DANGLING(pushDeletep(constp), constp);
        }
    }

    // Compute the loop invariant expressions of the assignments in 'loopp', which are evaluated
    // on every iteration, into temporaries assigned before 'frontp'. Returns the first of these
    // assignments, or 'frontp' if none.
    AstNode* hoistInvariants(AstLoop* loopp, AstNode* frontp) {
        // The variables written in the loop, unless it might write any variable
        std::unordered_set<const AstVar*> writtenVars;
        const bool writesAny = loopp->exists([&](AstNode* nodep) {
            if (VN_IS(nodep, CStmt)) return true;
            if (AstNodeExpr* const exprp = VN_CAST(nodep, NodeExpr)) {
                if (!exprp->isPure()) return true;
            }
            if (const AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
                if (!refp->access().isWriteOrRW()) return false;
                // A function argument might be a reference to any variable
                if (refp->varp()->isIO()) return true;
                writtenVars.emplace(refp->varp());
            }
            return false;
        });
        if (writesAny) return frontp;
        std::vector<AstNodeExpr*> exprps;
        for (AstNode* stmtp = loopp->stmtsp(); stmtp; stmtp = stmtp->nextp()) {
            if (AstNodeAssign* const assignp = VN_CAST(stmtp, NodeAssign)) {
                ReloopInvariants::collect(assignp->rhsp(), writtenVars, exprps);
            }
        }
        AstNode* headp = frontp;
        for (AstNodeExpr* const exprp : exprps) {
            FileLine* const flp = exprp->fileline();
            AstVar* const varp = new AstVar{
                flp, VVarType::STMTTEMP, "__Vilh" + std::to_string(++m_nTemps), exprp->dtypep()};
            m_cfuncp->addVarsp(varp);
            exprp->replaceWith(new AstVarRef{flp, varp, VAccess::READ});
            AstNode* const assignp
                = new AstAssign{flp, new AstVarRef{flp, varp, VAccess::WRITE}, exprp};
            frontp->addHereThisAsNext(assignp);
            if (headp == frontp) headp = assignp;
            ++m_statHoisted;
        }
        return headp;
    }

    // Replace the run of 'n' iterations of 'period' statements from the start of the run with a
    // loop. Returns the first node of the replacement, which is the loop initializer followed
    // by the loop.
    AstNode* makeLoop(uint32_t period, uint32_t n) {
        AstNodeStmt* const firstp = m_stmtps[0];
        AstNodeStmt* const bodyLastp = m_stmtps[period - 1];
        AstNode* const endp = m_stmtps[n * period - 1]->nextp();
        // Remove all but the first iteration, which becomes the loop body
        while (bodyLastp->nextp() != endp) {
            AstNode* const deadp = bodyLastp->nextp()->unlinkFrBack();
            VL_DO_DANGLING(pushDeletep(deadp), deadp);
        }
        FileLine* const flp = firstp->fileline();
        // Create the loop variable
        AstVar* const itp
            = new AstVar{flp, VVarType::STMTTEMP, "__Vilp" + std::to_string(++m_nTemps),
                         VFlagLogicPacked{}, 32};
        m_cfuncp->addVarsp(itp);
        // Replace the constants with the loop variable
        for (uint32_t k = 0; k < period; ++k) replaceConsts(m_body[k], itp);
        // Create the loop initializer
        AstNode* const initp
            = new AstAssign{flp, new AstVarRef{flp, itp, VAccess::WRITE}, new AstConst{flp, 0U}};
        firstp->addHereThisAsNext(initp);
        // Create the loop
        AstLoop* const loopp = new AstLoop{flp};
        initp->addNextHere(loopp);
        // Add the loop body
        for (AstNode* nodep = firstp; nodep != endp;) {
            AstNode* const nextp = nodep->nextp();
            loopp->addStmtsp(nodep->unlinkFrBack());
            nodep = nextp;
        }
        AstNode* const incp = new AstAssign{
            flp, new AstVarRef{flp, itp, VAccess::WRITE},
            new AstAdd{flp, new AstConst{flp, 1U}, new AstVarRef{flp, itp, VAccess::READ}}};
        loopp->addStmtsp(incp);
        // Create the loop condition
        AstNodeExpr* const condp
            = new AstGt{flp, new AstConst{flp, n}, new AstVarRef{flp, itp, VAccess::READ}};
        loopp->addStmtsp(new AstLoopTest{flp, loopp, condp});
        UINFOTREE(9, initp, "", "new");
        UINFOTREE(9, loopp, "", "new");
        return hoistInvariants(loopp, initp);
    }

    // If 'startp' starts a run of blocks of statements that only differ in constants, which
    // advance by a constant per block, reroll the run into a loop, reducing code size. Returns
    // the node now in place of 'startp', and the next statement that can start a run.
    std::pair<AstNode*, AstNode*> reroll(AstNode* startp) {
        AstNodeStmt* const firstp = VN_CAST(startp, NodeStmt);
        if (!firstp) return {startp, startp->nextp()};
        m_stmtps.clear();
        m_stmtps.push_back(firstp);
        // Gather the statements that can be in the loop body
        uint32_t maxPeriod = 0;
        for (; maxPeriod < MAX_PERIOD; ++maxPeriod) {
            AstNodeStmt* const stmtp = stmt(maxPeriod);
            if (!stmtp) break;
            if (m_body.size() == maxPeriod) m_body.emplace_back();
            BodyStmt& body = m_body[maxPeriod];
            body.m_stmtp = stmtp;
            if (!ReloopAnalysis::gather(stmtp, body.m_consts, body.m_types)) break;
        }
        if (!maxPeriod) return {startp, startp->nextp()};
        // The period covering the most statements, the shortest of those covering equally many
        uint32_t period = 0;
        uint32_t n = 0;
        uint32_t singleN = 1;
        for (uint32_t p = 1; p <= maxPeriod; ++p) {
            const uint32_t pn = runLength(p);
            if (p == 1) singleN = pn;
            if (pn >= m_limit && pn * p > n * period) {
                period = p;
                n = pn;
            }
        }
        if (!period) {
            // A run of single statements starting before its last statement has the same
            // strides, so ends at the same place. Skipping them makes this linear in the number
            // of statements, not in the limit.
            return {startp, singleN > 1 ? stmt(singleN - 1) : firstp->nextp()};
        }
        runLength(period);  // Set the deltas of the period chosen
        UINFO(6, "Reloop items=" << n << " period=" << period << " " << firstp);
        ++m_statReloops;
        m_statReItems += n;
        AstNode* const nextp = m_stmtps[n * period - 1]->nextp();
        return {makeLoop(period, n), nextp};
    }

    void rerollList(AstNode* headp) {
        for (AstNode* startp = headp; startp;) {
            // Outer level first, so siblings are compared before their contents are rerolled
            const std::pair<AstNode*, AstNode*> range = reroll(startp);
            for (AstNode* nodep = range.first; nodep != range.second; nodep = nodep->nextp()) {
                // Reroll children of compound statements
                if (AstIf* const ifp = VN_CAST(nodep, If)) {
                    rerollList(ifp->thensp());
                    rerollList(ifp->elsesp());
                } else if (AstLoop* const loopp = VN_CAST(nodep, Loop)) {
                    rerollList(loopp->stmtsp());
                } else if (AstJumpBlock* const blockp = VN_CAST(nodep, JumpBlock)) {
                    rerollList(blockp->stmtsp());
                } else if (AstCLocalScope* const scopep = VN_CAST(nodep, CLocalScope)) {
                    rerollList(scopep->stmtsp());
                }
            }
            startp = range.second;
        }
    }

    // VISITORS
    void visit(AstCFunc* nodep) override {
        VL_RESTORER(m_cfuncp);
        VL_RESTORER(m_nTemps);
        m_cfuncp = nodep;
        m_nTemps = 0;
        rerollList(nodep->stmtsp());
    }
    //--------------------
    void visit(AstVar*) override {}  // Accelerate
    void visit(AstNodeExpr*) override {}  // Accelerate
    void visit(AstNode* nodep) override { iterateChildren(nodep); }

public:
    // CONSTRUCTORS
    explicit ReloopVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~ReloopVisitor() override {
        V3Stats::addStat("Optimizations, Reloops", m_statReloops);
        V3Stats::addStat("Optimizations, Reloop iterations", m_statReItems);
        V3Stats::addStat("Optimizations, Reloop hoisted expressions", m_statHoisted);
    }
};

//######################################################################
// Reloop class functions

void V3Reloop::reloopAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { ReloopVisitor{nodep}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("reloop", 0, dumpTreeEitherLevel() >= 6);
}
