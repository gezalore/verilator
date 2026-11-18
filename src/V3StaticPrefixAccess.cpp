// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Variable bits accessed through longest static prefixes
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
// Gather the bits of the variables a process reads and writes through the
// longest static prefix of an expression (IEEE 1800-2023 11.5.3). Every
// variable has a linear bit space: a packed type is its bits, an unpacked
// array is its elements in order, and an unpacked structure is its members in
// order. Any other type is a single opaque unit.
//
//*************************************************************************

#include "V3PchAstNoMT.h"  // VL_MT_DISABLED_CODE_UNIT

#include "V3StaticPrefixAccess.h"

#include <algorithm>
#include <limits>
#include <unordered_map>
#include <vector>

VL_DEFINE_DEBUG_FUNCTIONS;

//######################################################################
// Gather the bits read and written by a process

class StaticPrefixAccessVisitor final : public VNVisitorConst {
    // TYPES
    using Bits = std::pair<uint64_t, uint64_t>;  // Bits [first, second) of a variable
    // The longest static prefix of an expression
    struct Prefix final {
        AstVarRef* m_refp = nullptr;  // The variable reference, nullptr if not a variable
        Bits m_bits;  // The bits of the variable it refers to
        bool m_static = false;  // The expression is static so far
    };

    // STATE
    // Number of bits in the bit space of each data type
    std::unordered_map<const AstNodeDType*, uint64_t> m_sizes;
    // Bits of each member of each unpacked structure
    std::unordered_map<const AstStructDType*, std::unordered_map<std::string, Bits>> m_members;
    std::unordered_map<const AstVarScope*, std::vector<Bits>> m_reads;  // Bits read
    std::unordered_map<const AstVarScope*, std::vector<Bits>> m_writes;  // Bits written

    // METHODS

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
            std::unordered_map<std::string, Bits>& members = m_members[sdtypep];
            result = 0;
            for (const AstMemberDType* const memberp : sdtypep->memberspList()) {
                const uint64_t memberSize = size(memberp->subDTypep());
                members.emplace(memberp->name(), Bits{result, result + memberSize});
                result += memberSize;
            }
        } else if (dtypep->isIntegralOrPacked()) {
            result = std::max(dtypep->width(), 1);
        }
        m_sizes.emplace(dtypep, result);
        return result;
    }

    // Narrow a static prefix to 'width' bits at 'offset' within it, an out of range part to none
    static void narrow(Prefix& prefix, uint64_t offset, uint64_t width) {
        if (!prefix.m_static) return;
        const uint64_t lo = prefix.m_bits.first;
        const uint64_t size = prefix.m_bits.second - lo;
        prefix.m_bits = {lo + std::min(offset, size), lo + std::min(offset + width, size)};
    }

    // The longest static prefix of the given expression
    Prefix locate(AstNodeExpr* nodep) {
        if (AstVarRef* const refp = VN_CAST(nodep, VarRef)) {
            return {refp, {0, size(refp->varScopep()->dtypep())}, true};
        }
        if (AstSel* const selp = VN_CAST(nodep, Sel)) {
            Prefix prefix = locate(selp->fromp());
            const AstConst* const lsbp = VN_CAST(selp->lsbp(), Const);
            if (lsbp && lsbp->num().fitsInUInt()) {
                narrow(prefix, lsbp->num().toUInt(), selp->widthConst());
            } else {
                prefix.m_static = false;
            }
            return prefix;
        }
        if (AstArraySel* const aselp = VN_CAST(nodep, ArraySel)) {
            Prefix prefix = locate(aselp->fromp());
            const AstUnpackArrayDType* const adtypep
                = VN_CAST(aselp->fromp()->dtypep()->skipRefp(), UnpackArrayDType);
            const AstConst* const idxp = VN_CAST(aselp->bitp(), Const);
            if (adtypep && idxp && idxp->num().fitsInUInt()) {
                const uint64_t width = size(adtypep->subDTypep());
                narrow(prefix, idxp->num().toUInt() * width, width);
            } else {
                prefix.m_static = false;
            }
            return prefix;
        }
        if (AstStructSel* const sselp = VN_CAST(nodep, StructSel)) {
            Prefix prefix = locate(sselp->fromp());
            const AstStructDType* const sdtypep
                = VN_CAST(sselp->fromp()->dtypep()->skipRefp(), StructDType);
            if (sdtypep && !sdtypep->packed()) {
                size(sdtypep);  // Computes the members
                const std::unordered_map<std::string, Bits>& members = m_members[sdtypep];
                const auto it = members.find(sselp->name());
                UASSERT_OBJ(it != members.end(), sselp, "Unknown member");
                narrow(prefix, it->second.first, it->second.second - it->second.first);
            } else {
                prefix.m_static = false;
            }
            return prefix;
        }
        return {};
    }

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
        const Prefix prefix = locate(nodep);
        if (!prefix.m_refp) {
            iterateChildrenConst(nodep);
            return;
        }
        const AstVarScope* const vscp = prefix.m_refp->varScopep();
        const VAccess access = prefix.m_refp->access();
        if (access.isReadOrRW()) m_reads[vscp].emplace_back(prefix.m_bits);
        if (access.isWriteOrRW() && !vscp->varp()->ignoreSchedWrite()) {
            m_writes[vscp].emplace_back(prefix.m_bits);
        }
        iterateIndices(nodep);
    }
    void visit(AstNode* nodep) override { iterateChildrenConst(nodep); }

    // CONSTRUCTOR
    explicit StaticPrefixAccessVisitor(AstNodeProcedure* procp) { iterateConst(procp); }

public:
    // The variables the given process reads bits of that it does not write
    static std::unordered_set<const AstVarScope*> readNotWritten(AstNodeProcedure* procp) {
        StaticPrefixAccessVisitor visitor{procp};
        std::unordered_set<const AstVarScope*> result;
        for (const auto& pair : visitor.m_reads) {
            // Sort and merge the bits written
            std::vector<Bits>& writes = visitor.m_writes[pair.first];
            std::sort(writes.begin(), writes.end());
            std::vector<Bits> merged;
            for (const Bits& bits : writes) {
                if (!merged.empty() && bits.first <= merged.back().second) {
                    merged.back().second = std::max(merged.back().second, bits.second);
                } else {
                    merged.emplace_back(bits);
                }
            }
            // Check each read is within the last merged bits starting at or before it
            for (const Bits& bits : pair.second) {
                if (bits.first == bits.second) continue;  // Out of range
                const auto it
                    = std::upper_bound(merged.begin(), merged.end(),
                                       Bits{bits.first, std::numeric_limits<uint64_t>::max()});
                if (it == merged.begin() || std::prev(it)->second < bits.second) {
                    result.emplace(pair.first);
                    break;
                }
            }
        }
        return result;
    }
};

//######################################################################
// V3StaticPrefixAccess class functions

std::unordered_set<const AstVarScope*>
V3StaticPrefixAccess::readNotWritten(AstNodeProcedure* procp) {
    return StaticPrefixAccessVisitor::readNotWritten(procp);
}
