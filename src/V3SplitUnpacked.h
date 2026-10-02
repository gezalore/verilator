// -*- mode: C++; c-file-style: "cc-mode" -*-
//*************************************************************************
// DESCRIPTION: Verilator: Split unpacked variables into separate pieces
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

#ifndef VERILATOR_V3SPLITUNPACKED_H_
#define VERILATOR_V3SPLITUNPACKED_H_

#include "verilatedos.h"

//============================================================================

class AstNetlist;

class V3SplitUnpacked final {
public:
    static void splitUnpackedAll(AstNetlist* nodep) VL_MT_DISABLED;
};

#endif  // Guard
