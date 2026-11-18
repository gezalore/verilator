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

#ifndef VERILATOR_V3STATICPREFIXACCESS_H_
#define VERILATOR_V3STATICPREFIXACCESS_H_

#include "config_build.h"
#include "verilatedos.h"

#include <unordered_set>

class AstNodeProcedure;
class AstVarScope;

//============================================================================

class V3StaticPrefixAccess final {
public:
    // The variables the given process reads bits of that it does not write. Writes to variables
    // with ignoreSchedWrite() do not count.
    static std::unordered_set<const AstVarScope*>
    readNotWritten(AstNodeProcedure* procp) VL_MT_DISABLED;
};

#endif  // Guard
