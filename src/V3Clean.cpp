// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Add temporaries, such as for clean nodes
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
// V3Clean's Transformations:
//
// Each module:
//      For each expression, if it requires a clean operand,
//      and the operand is dirty, insert a CLEAN node.
//      Resize operands (but not variables, variable selects, or formatting metadata)
//      to C++ 32/64/wide types.
//      Copy all width() values to widthMin() so RANGE, etc can still see orig widths
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3Clean.h"

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Clean state, as a visitor of each AstNode

class CleanVisitor final : public VNVisitor {
    // NODE STATE
    // Entire netlist:
    //  AstNode::user1()        -> CleanState.  For this node, 0==UNKNOWN
    //  AstNode::user2()        -> bool.  True indicates widthMin has been propagated
    //  AstNodeDType::user3()   -> AstNodeDType*.  Alternative node with C size
    const VNUser1InUse m_inuser1;
    const VNUser2InUse m_inuser2;
    const VNUser3InUse m_inuser3;

    // TYPES
    enum CleanState : uint8_t { CS_UNKNOWN, CS_CLEAN, CS_DIRTY };

    // STATE - for current visit position (use VL_RESTORER)
    const AstNodeModule* m_modp = nullptr;

    // METHODS

    // Width resetting
    int cppWidth(const AstNode* nodep) {
        if (nodep->width() <= VL_IDATASIZE) {
            return VL_IDATASIZE;
        } else if (nodep->width() <= VL_QUADSIZE) {
            return VL_QUADSIZE;
        } else {
            return nodep->widthWords() * VL_EDATASIZE;
        }
    }
    void setCppWidth(AstNode* nodep) {
        nodep->user2(true);  // Don't resize it again
        AstNodeDType* const old_dtypep = nodep->dtypep();
        const int width = cppWidth(nodep);  // widthMin is unchanged
        if (old_dtypep->width() != width) {
            // Since any given dtype's cppWidth() is the same, we can just
            // remember one conversion for each, and reuse it
            if (AstNodeDType* const new_dtypep = VN_CAST(old_dtypep->user3p(), NodeDType)) {
                nodep->dtypep(new_dtypep);
            } else {
                nodep->dtypeChgWidth(width, nodep->widthMin());
                AstNodeDType* const new_dtypep2 = nodep->dtypep();
                UASSERT_OBJ(new_dtypep2 != old_dtypep, nodep,
                            "Dtype didn't change when width changed");
                old_dtypep->user3p(new_dtypep2);  // Remember for next time
            }
        }
    }
    void computeCppWidth(AstNode* nodep) {
        if (!nodep->user2() && nodep->hasDType()) {
            AstNodeDType* const dtypep = nodep->dtypep()->skipRefp();
            if (VN_IS(nodep, Var)  //
                || VN_IS(nodep, NodeDType)  // Don't want to change variable widths!
                || VN_IS(nodep, NodeSel)  // Array selects should reflect variable widths
                || VN_IS(nodep, SFormatArg)  // Retain the logical argument type, not storage width
                || VN_IS(dtypep, AssocArrayDType)  // Or arrays
                || VN_IS(dtypep, WildcardArrayDType) || VN_IS(dtypep, DynArrayDType)
                || VN_IS(dtypep, ClassRefDType) || VN_IS(dtypep, QueueDType)
                || VN_IS(dtypep, StreamDType) || VN_IS(dtypep, UnpackArrayDType)
                || VN_IS(dtypep, UnsizedArrayDType) || VN_IS(dtypep, CoverCrossDType)
                || VN_IS(dtypep, CoverpointDType) || VN_IS(dtypep, VoidDType)) {
            } else {
                const AstNodeUOrStructDType* const uOrStructDTypep
                    = VN_CAST(dtypep, NodeUOrStructDType);
                if (!uOrStructDTypep || uOrStructDTypep->packed()) setCppWidth(nodep);
            }
        }
    }

    // Store the clean state in the userp on each node
    void setCleanState(AstNode* nodep, CleanState clean) { nodep->user1(clean); }
    CleanState getCleanState(const AstNode* nodep) {
        return static_cast<CleanState>(nodep->user1());
    }
    bool isClean(AstNode* nodep) {
        const CleanState clstate = getCleanState(nodep);
        if (clstate == CS_CLEAN) return true;
        if (clstate == CS_DIRTY) return false;
        nodep->v3fatalSrc("Unknown clean state on node: " + nodep->prettyTypeNameQ());
        return false;
    }
    void setClean(AstNode* nodep, bool isClean) {
        computeCppWidth(nodep);  // Just to be sure it's in widthMin
        const bool wholeUint
            = (nodep->widthMin() == VL_IDATASIZE || nodep->widthMin() == VL_QUADSIZE
               || (nodep->widthMin() % VL_EDATASIZE) == 0);
        setCleanState(nodep, ((isClean || wholeUint) ? CS_CLEAN : CS_DIRTY));
    }

    // Operate on nodes
    void insertClean(AstNodeExpr* nodep) {  // We'll insert ABOVE passed node
        UINFO(4, "  NeedClean " << nodep);
        VNRelinker relinkHandle;
        nodep->unlinkFrBack(&relinkHandle);
        //
        computeCppWidth(nodep);
        V3Number mask{nodep, cppWidth(nodep)};
        mask.setMask(nodep->widthMin());
        AstNode* const cleanp
            = new AstAnd{nodep->fileline(), new AstConst{nodep->fileline(), mask}, nodep};
        cleanp->dtypeFrom(nodep);  // Otherwise the AND normally picks LHS
        relinkHandle.relink(cleanp);
    }
    void ensureClean(AstNodeExpr* nodep) {
        computeCppWidth(nodep);
        if (!isClean(nodep)) insertClean(nodep);
    }
    void ensureCleanAndNext(AstNode* nodep) {
        for (AstNode* const argp : VNList<AstNode>{nodep}) {
            if (AstNodeExpr* const exprp = VN_CAST(argp, NodeExpr)) ensureClean(exprp);
        }
    }

    // True if the output of 'nodep' has extra upper bits zero
    static bool cleanOut(const AstNodeExpr* nodep) {
        using Subtype = AstNodeExpr::Subtype;
        switch (nodep->subtype()) {
        case Subtype::AcosD:
        case Subtype::AcoshD:
        case Subtype::AddD:
        case Subtype::AddrOfCFunc:
        case Subtype::ArraySel:
        case Subtype::AsinD:
        case Subtype::AsinhD:
        case Subtype::AssocSel:
        case Subtype::AtanD:
        case Subtype::AtanhD:
        case Subtype::AtoN:
        case Subtype::CCall:
        case Subtype::CCast:
        case Subtype::CExpr:
        case Subtype::CFuncHard:
        case Subtype::CMethodCall:
        case Subtype::CNew:
        case Subtype::CReset:
        case Subtype::CastDynamic:
        case Subtype::CeilD:
        case Subtype::CompareNN:
        case Subtype::Concat:
        case Subtype::ConcatN:
        case Subtype::ConsArray:
        case Subtype::ConsAssoc:
        case Subtype::ConsDynArray:
        case Subtype::ConsQueue:
        case Subtype::ConsStruct:
        case Subtype::ConsWildcard:
        case Subtype::Const:
        case Subtype::CosD:
        case Subtype::CoshD:
        case Subtype::CvtArrayToArray:
        case Subtype::CvtArrayToPacked:
        case Subtype::CvtArrayToString:
        case Subtype::CvtPackString:
        case Subtype::CvtPackedToArray:
        case Subtype::CvtQueueToUnpack:
        case Subtype::CvtStringToQueue:
        case Subtype::CvtUnpackToQueue:
        case Subtype::CvtUnpackToUnpack:
        case Subtype::DivD:
        case Subtype::DynArraySel:
        case Subtype::EmptyQueue:
        case Subtype::EnumItemRef:
        case Subtype::Eq:
        case Subtype::EqCase:
        case Subtype::EqD:
        case Subtype::EqN:
        case Subtype::EqT:
        case Subtype::EqWild:
        case Subtype::ExpD:
        case Subtype::ExprStmt:
        case Subtype::Extend:
        case Subtype::FEof:
        case Subtype::FError:
        case Subtype::FOpen:
        case Subtype::FOpenMcd:
        case Subtype::FloorD:
        case Subtype::GatePin:
        case Subtype::GetInitialRandomSeed:
        case Subtype::GetcN:
        case Subtype::GetcRefN:
        case Subtype::Gt:
        case Subtype::GtD:
        case Subtype::GtN:
        case Subtype::GtS:
        case Subtype::Gte:
        case Subtype::GteD:
        case Subtype::GteN:
        case Subtype::GteS:
        case Subtype::InferredDisable:
        case Subtype::LambdaArgRef:
        case Subtype::LenN:
        case Subtype::Log10D:
        case Subtype::LogAnd:
        case Subtype::LogD:
        case Subtype::LogEq:
        case Subtype::LogIf:
        case Subtype::LogNot:
        case Subtype::LogOr:
        case Subtype::Lt:
        case Subtype::LtD:
        case Subtype::LtN:
        case Subtype::LtS:
        case Subtype::Lte:
        case Subtype::LteD:
        case Subtype::LteN:
        case Subtype::LteS:
        case Subtype::MatchMasked:
        case Subtype::MemberRef:
        case Subtype::MostSetBitP1:
        case Subtype::MulD:
        case Subtype::NToI:
        case Subtype::NegateD:
        case Subtype::Neq:
        case Subtype::NeqCase:
        case Subtype::NeqD:
        case Subtype::NeqN:
        case Subtype::NeqT:
        case Subtype::NeqWild:
        case Subtype::NewCopy:
        case Subtype::NewDynamic:
        case Subtype::NullCheck:
        case Subtype::OneHot:
        case Subtype::OneHot0:
        case Subtype::PutcN:
        case Subtype::QueueSel:
        case Subtype::RedAnd:
        case Subtype::RedOr:
        case Subtype::ResizeLValue:
        case Subtype::SAnd:
        case Subtype::SFormatArg:
        case Subtype::SIntersect:
        case Subtype::SOr:
        case Subtype::SThroughout:
        case Subtype::SWithin:
        case Subtype::ScopeName:
        case Subtype::ShiftR:
        case Subtype::ShiftROvr:
        case Subtype::SinD:
        case Subtype::SinhD:
        case Subtype::SqrtD:
        case Subtype::StackTraceF:
        case Subtype::StreamL:
        case Subtype::SubD:
        case Subtype::SubstrN:
        case Subtype::SystemF:
        case Subtype::TanD:
        case Subtype::TanhD:
        case Subtype::TestPlusArgs:
        case Subtype::ThisRef:
        case Subtype::Time:
        case Subtype::TimeD:
        case Subtype::TimePrecision:
        case Subtype::TimeUnit:
        case Subtype::ToLowerN:
        case Subtype::ToStringN:
        case Subtype::ToUpperN:
        case Subtype::Triggered:
        case Subtype::URandomRange:
        case Subtype::Unbounded:
        case Subtype::ValuePlusArgs:
        case Subtype::VarRef:
        case Subtype::VarXRef:
        case Subtype::WildcardSel:
        case Subtype::WordSel:  //
            return true;
        case Subtype::Add:
        case Subtype::Atan2D:
        case Subtype::BitsToRealD:
        case Subtype::CExprUser:
        case Subtype::CLog2:
        case Subtype::CastWrap:
        case Subtype::Cond:
        case Subtype::CountBits:
        case Subtype::CountOnes:
        case Subtype::Dist:
        case Subtype::DistChiSquare:
        case Subtype::DistErlang:
        case Subtype::DistExponential:
        case Subtype::DistNormal:
        case Subtype::DistPoisson:
        case Subtype::DistT:
        case Subtype::DistUniform:
        case Subtype::Div:
        case Subtype::DivS:
        case Subtype::ExtendS:
        case Subtype::FGetC:
        case Subtype::FGetS:
        case Subtype::FRead:
        case Subtype::FRewind:
        case Subtype::FScanF:
        case Subtype::FSeek:
        case Subtype::FTell:
        case Subtype::FUngetC:
        case Subtype::HypotD:
        case Subtype::ISToRD:
        case Subtype::IToRD:
        case Subtype::Inside:
        case Subtype::InsideRange:
        case Subtype::IsUnbounded:
        case Subtype::IsUnknown:
        case Subtype::Matches:
        case Subtype::ModDiv:
        case Subtype::ModDivS:
        case Subtype::Mul:
        case Subtype::MulS:
        case Subtype::Negate:
        case Subtype::Not:
        case Subtype::PatternStar:
        case Subtype::PatternVar:
        case Subtype::Pow:
        case Subtype::PowD:
        case Subtype::PowSS:
        case Subtype::PowSU:
        case Subtype::PowUS:
        case Subtype::RToIRoundS:
        case Subtype::RToIS:
        case Subtype::Rand:
        case Subtype::RandRNG:
        case Subtype::RealToBits:
        case Subtype::RedXor:
        case Subtype::Replicate:
        case Subtype::ReplicateN:
        case Subtype::SScanF:
        case Subtype::Sel:
        case Subtype::ShiftL:
        case Subtype::ShiftLOvr:
        case Subtype::ShiftRS:
        case Subtype::ShiftRSOvr:
        case Subtype::Signed:
        case Subtype::SliceSel:
        case Subtype::StreamR:
        case Subtype::Sub:
        case Subtype::TaggedExpr:
        case Subtype::TaggedPattern:
        case Subtype::TimeImport:
        case Subtype::Unsigned:
        case Subtype::Xor:  //
            return false;
        case Subtype::CMethodHard:  //
            return VN_AS(nodep, CMethodHard)->method().isClean();
        case Subtype::StructSel:  // Not a union
            return VN_IS(VN_AS(nodep, StructSel)->memberp()->parentp(), StructDType);
        case Subtype::AbortOn:
        case Subtype::And:
        case Subtype::AttrOf:
        case Subtype::BufIf1:
        case Subtype::Cast:
        case Subtype::CastParse:
        case Subtype::CastSize:
        case Subtype::CellArrayRef:
        case Subtype::CellRef:
        case Subtype::ClassOrPackageRef:
        case Subtype::ConstraintRef:
        case Subtype::CoverageControl:
        case Subtype::Dot:
        case Subtype::Eventually:
        case Subtype::Falling:
        case Subtype::Fell:
        case Subtype::FuncRef:
        case Subtype::Future:
        case Subtype::Implication:
        case Subtype::MethodCall:
        case Subtype::New:
        case Subtype::Or:
        case Subtype::PExpr:
        case Subtype::ParseHolder:
        case Subtype::ParseRef:
        case Subtype::Past:
        case Subtype::Pattern:
        case Subtype::PostDec:
        case Subtype::PostInc:
        case Subtype::PreDec:
        case Subtype::PreInc:
        case Subtype::PropAlways:
        case Subtype::Rising:
        case Subtype::Rose:
        case Subtype::SClocked:
        case Subtype::SConsRep:
        case Subtype::SExpr:
        case Subtype::SFormatF:
        case Subtype::SGotoRep:
        case Subtype::SNonConsRep:
        case Subtype::Sampled:
        case Subtype::SchemaRef:
        case Subtype::SelBit:
        case Subtype::SelExtract:
        case Subtype::SelMinus:
        case Subtype::SelPlus:
        case Subtype::Stable:
        case Subtype::Steady:
        case Subtype::SysIgnore:
        case Subtype::TaskRef:
        case Subtype::UnlinkedRef:
        case Subtype::Until:
        case Subtype::WithParse:  //
            break;
        }
        nodep->v3fatalSrc("Unexpected node type");
    }
    // Clean the operands of 'nodep' that must have extra upper bits zero
    void ensureCleanOperands(const AstNodeUniop* nodep) {
        using Subtype = AstNodeUniop::Subtype;
        switch (nodep->subtype()) {
        case Subtype::AtoN:
        case Subtype::CCast:
        case Subtype::CLog2:
        case Subtype::CountOnes:
        case Subtype::CvtPackString:
        case Subtype::Extend:
        case Subtype::ExtendS:
        case Subtype::FEof:
        case Subtype::FGetC:
        case Subtype::ISToRD:
        case Subtype::IToRD:
        case Subtype::LenN:
        case Subtype::LogNot:
        case Subtype::MostSetBitP1:
        case Subtype::NToI:
        case Subtype::NullCheck:
        case Subtype::OneHot:
        case Subtype::OneHot0:
        case Subtype::RedAnd:
        case Subtype::RedOr:
        case Subtype::ResizeLValue:
        case Subtype::ToLowerN:
        case Subtype::ToStringN:
        case Subtype::ToUpperN:  //
            ensureClean(nodep->lhsp());
            break;
        case Subtype::RedXor: {
            const int width = nodep->lhsp()->width();
            if (width != 1 && width != 2 && width != 4 && width != 8 && width != 16) {
                ensureClean(nodep->lhsp());
            }
            break;
        }
        case Subtype::AcosD:
        case Subtype::AcoshD:
        case Subtype::AsinD:
        case Subtype::AsinhD:
        case Subtype::AtanD:
        case Subtype::AtanhD:
        case Subtype::BitsToRealD:
        case Subtype::CastWrap:
        case Subtype::CeilD:
        case Subtype::CosD:
        case Subtype::CoshD:
        case Subtype::ExpD:
        case Subtype::FloorD:
        case Subtype::IsUnbounded:
        case Subtype::IsUnknown:
        case Subtype::Log10D:
        case Subtype::LogD:
        case Subtype::Negate:
        case Subtype::NegateD:
        case Subtype::Not:
        case Subtype::RToIRoundS:
        case Subtype::RToIS:
        case Subtype::RealToBits:
        case Subtype::Signed:
        case Subtype::SinD:
        case Subtype::SinhD:
        case Subtype::SqrtD:
        case Subtype::TanD:
        case Subtype::TanhD:
        case Subtype::TimeImport:
        case Subtype::Unsigned:  //
            break;
        case Subtype::PostDec:
        case Subtype::PostInc:
        case Subtype::PreDec:
        case Subtype::PreInc:  //
            nodep->v3fatalSrc("Unexpected node type");
        }
    }
    void ensureCleanOperands(const AstNodeBiop* nodep) {
        using Subtype = AstNodeBiop::Subtype;
        switch (nodep->subtype()) {
        case Subtype::CastDynamic:
        case Subtype::CompareNN:
        case Subtype::Concat:
        case Subtype::ConcatN:
        case Subtype::Div:
        case Subtype::DivS:
        case Subtype::Eq:
        case Subtype::EqCase:
        case Subtype::EqWild:
        case Subtype::FGetS:
        case Subtype::FUngetC:
        case Subtype::GetcN:
        case Subtype::GetcRefN:
        case Subtype::Gt:
        case Subtype::GtS:
        case Subtype::Gte:
        case Subtype::GteS:
        case Subtype::LogAnd:
        case Subtype::LogEq:
        case Subtype::LogIf:
        case Subtype::LogOr:
        case Subtype::Lt:
        case Subtype::LtS:
        case Subtype::Lte:
        case Subtype::LteS:
        case Subtype::ModDiv:
        case Subtype::ModDivS:
        case Subtype::Mul:
        case Subtype::MulS:
        case Subtype::Neq:
        case Subtype::NeqCase:
        case Subtype::NeqWild:
        case Subtype::Pow:
        case Subtype::PowSS:
        case Subtype::PowSU:
        case Subtype::PowUS:
        case Subtype::Replicate:
        case Subtype::ReplicateN:
        case Subtype::SAnd:
        case Subtype::SIntersect:
        case Subtype::SOr:
        case Subtype::SThroughout:
        case Subtype::SWithin:
        case Subtype::Sel:
        case Subtype::ShiftR:
        case Subtype::ShiftROvr:
        case Subtype::ShiftRS:
        case Subtype::ShiftRSOvr:
        case Subtype::StreamL:
        case Subtype::URandomRange:
        case Subtype::WordSel:
            ensureClean(nodep->lhsp());
            ensureClean(nodep->rhsp());
            break;
        case Subtype::ArraySel:
        case Subtype::AssocSel:
        case Subtype::DynArraySel:
        case Subtype::QueueSel:
        case Subtype::ShiftL:
        case Subtype::ShiftLOvr:
        case Subtype::WildcardSel:  //
            ensureClean(nodep->rhsp());
            break;
        case Subtype::Add:
        case Subtype::AddD:
        case Subtype::And:
        case Subtype::Atan2D:
        case Subtype::BufIf1:
        case Subtype::DistChiSquare:
        case Subtype::DistExponential:
        case Subtype::DistPoisson:
        case Subtype::DistT:
        case Subtype::DivD:
        case Subtype::EqD:
        case Subtype::EqN:
        case Subtype::EqT:
        case Subtype::GtD:
        case Subtype::GtN:
        case Subtype::GteD:
        case Subtype::GteN:
        case Subtype::HypotD:
        case Subtype::LtD:
        case Subtype::LtN:
        case Subtype::LteD:
        case Subtype::LteN:
        case Subtype::MulD:
        case Subtype::NeqD:
        case Subtype::NeqN:
        case Subtype::NeqT:
        case Subtype::Or:
        case Subtype::PowD:
        case Subtype::StreamR:
        case Subtype::Sub:
        case Subtype::SubD:
        case Subtype::Xor:  //
            break;
        }
    }
    void ensureCleanOperands(const AstNodeQuadop* nodep) {
        using Subtype = AstNodeQuadop::Subtype;
        switch (nodep->subtype()) {
        case Subtype::CountBits:
            ensureClean(nodep->lhsp());
            ensureClean(nodep->rhsp());
            ensureClean(nodep->thsp());
            ensureClean(nodep->fhsp());
            break;
        }
    }

    // Base type handling methods
    void operandBiop(AstNodeBiop* nodep) {
        iterateChildren(nodep);
        computeCppWidth(nodep);
        ensureCleanOperands(nodep);
        // no setClean.. must do it in each user routine.
    }
    void operandQuadop(AstNodeQuadop* nodep) {
        iterateChildren(nodep);
        computeCppWidth(nodep);
        ensureCleanOperands(nodep);
        // no setClean.. must do it in each user routine.
    }

    // VISITORS
    void visit(AstNodeModule* nodep) override {
        VL_RESTORER(m_modp);
        m_modp = nodep;
        iterateChildren(nodep);
    }
    void visit(AstNodeUniop* nodep) override {
        iterateChildren(nodep);
        computeCppWidth(nodep);
        ensureCleanOperands(nodep);
        setClean(nodep, cleanOut(nodep));
    }
    void visit(AstNodeBiop* nodep) override {
        operandBiop(nodep);
        setClean(nodep, cleanOut(nodep));
    }
    void visit(AstAnd* nodep) override {
        operandBiop(nodep);
        setClean(nodep, isClean(nodep->lhsp()) || isClean(nodep->rhsp()));
    }
    void visit(AstXor* nodep) override {
        operandBiop(nodep);
        setClean(nodep, isClean(nodep->lhsp()) && isClean(nodep->rhsp()));
    }
    void visit(AstOr* nodep) override {
        operandBiop(nodep);
        setClean(nodep, isClean(nodep->lhsp()) && isClean(nodep->rhsp()));
    }
    void visit(AstNodeQuadop* nodep) override {
        operandQuadop(nodep);
        setClean(nodep, cleanOut(nodep));
    }
    void visit(AstExprStmt* nodep) override {
        iterateChildren(nodep);
        computeCppWidth(nodep);
        setClean(nodep, isClean(nodep->resultp()));
    }
    void visit(AstNodeExpr* nodep) override {
        iterateChildren(nodep);
        computeCppWidth(nodep);
        setClean(nodep, cleanOut(nodep));
    }
    void visit(AstNodeAssign* nodep) override {
        iterateChildren(nodep);
        computeCppWidth(nodep);
        ensureClean(nodep->rhsp());
    }
    void visit(AstScopeName* nodep) override {  //
        setClean(nodep, true);
    }
    void visit(AstCNew* nodep) override {
        iterateChildren(nodep);
        setClean(nodep, true);
    }
    // Constructor values are stored, so must be clean
    void visit(AstConsAssoc* nodep) override {
        iterateChildren(nodep);
        if (nodep->defaultp()) ensureClean(nodep->defaultp());
        setClean(nodep, true);
    }
    void visit(AstConsDynArray* nodep) override {
        iterateChildren(nodep);
        if (nodep->defaultp()) ensureClean(nodep->defaultp());
        setClean(nodep, true);
    }
    void visit(AstConsQueue* nodep) override {
        iterateChildren(nodep);
        if (nodep->defaultp()) ensureClean(nodep->defaultp());
        setClean(nodep, true);
    }
    void visit(AstConsWildcard* nodep) override {
        iterateChildren(nodep);
        if (nodep->defaultp()) ensureClean(nodep->defaultp());
        setClean(nodep, true);
    }
    void visit(AstNodeConsItem* nodep) override {
        iterateChildren(nodep);
        ensureClean(nodep->valuep());
    }
    void visit(AstMatchMasked* nodep) override {
        iterateChildren(nodep);
        ensureClean(nodep->lhsp());
        setClean(nodep, true);
    }
    void visit(AstSel* nodep) override {
        operandBiop(nodep);
        setClean(nodep, cleanOut(nodep));
    }
    void visit(AstCExprUser* nodep) override {
        iterateChildren(nodep);
        computeCppWidth(nodep);
        setClean(nodep, false);
        // We always clean, as we don't trust those pesky users.
        if (!VN_IS(nodep->backp(), And)) insertClean(nodep);
        ensureCleanAndNext(nodep->nodesp());
    }
    void visit(AstTypedef* nodep) override {
        // No cleaning, or would loose pointer to enum
        iterateChildren(nodep);
    }
    void visit(AstParamTypeDType* nodep) override {
        // No cleaning, or would loose pointer to enum
        iterateChildren(nodep);
    }

    // Control flow operators
    void visit(AstCond* nodep) override {
        iterateChildren(nodep);
        ensureClean(nodep->condp());
        setClean(nodep, isClean(nodep->thenp()) && isClean(nodep->elsep()));
    }
    void visit(AstLoop* nodep) override { iterateChildren(nodep); }
    void visit(AstLoopTest* nodep) override {
        iterateChildren(nodep);
        ensureClean(nodep->condp());
    }
    void visit(AstIf* nodep) override {
        iterateChildren(nodep);
        ensureClean(nodep->condp());
    }
    void visit(AstSFormatArg* nodep) override {
        iterateChildren(nodep);
        ensureCleanAndNext(nodep->exprp());
        setClean(nodep, true);
    }
    void visit(AstSFormatF* nodep) override {
        iterateChildren(nodep);
        ensureCleanAndNext(nodep->exprsp());
        setClean(nodep, true);  // generates a string, so not relevant
    }
    void visit(AstCStmt* nodep) override {
        iterateChildren(nodep);
        ensureCleanAndNext(nodep->nodesp());
    }
    void visit(AstCStmtUser* nodep) override {
        iterateChildren(nodep);
        ensureCleanAndNext(nodep->nodesp());
    }
    void visit(AstNodeCCall* nodep) override {
        iterateChildren(nodep);
        ensureCleanAndNext(nodep->argsp());
        setClean(nodep, true);
    }
    void visit(AstNbaEnqueue* nodep) override {
        iterateChildren(nodep);
        ensureCleanAndNext(nodep->argsp());
    }
    void visit(AstCMethodHard* nodep) override {
        iterateChildren(nodep);
        ensureCleanAndNext(nodep->pinsp());
        setClean(nodep, cleanOut(nodep));
    }
    void visit(AstWith* nodep) override {
        iterateChildren(nodep);
        setClean(nodep, true);
    }
    void visit(AstCReturn* nodep) override {
        iterateChildren(nodep);
        ensureClean(nodep->lhsp());
        setClean(nodep, true);
    }
    void visit(AstIntfRef* nodep) override {
        iterateChildren(nodep);
        setClean(nodep, true);  // generates a string, so not relevant
    }

    //--------------------
    // Default: Just iterate
    void visit(AstNode* nodep) override {
        iterateChildren(nodep);
        computeCppWidth(nodep);
    }

public:
    // CONSTRUCTORS
    explicit CleanVisitor(AstNetlist* nodep) { iterate(nodep); }
    ~CleanVisitor() override = default;
};

//######################################################################
// Clean class functions

void V3Clean::cleanAll(AstNetlist* nodep) {
    UINFO(2, __FUNCTION__ << ":");
    { CleanVisitor{nodep}; }  // Destruct before checking
    V3Global::dumpCheckGlobalTree("clean", 0, dumpTreeEitherLevel() >= 3);
}
