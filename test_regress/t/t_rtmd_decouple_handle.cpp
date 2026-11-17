// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include "verilated.h"

#include VM_PREFIX_INCLUDE

#include <memory>

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    // Tracing is never turned on, so logic only read by the descriptors need not run
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get()}};

    topp->clk = 0;
    for (int i = 0; i < 100 && !contextp->gotFinish(); ++i) {
        contextp->timeInc(5);
        topp->clk = !topp->clk;
        topp->eval();
    }

    topp->final();
    return 0;
}
