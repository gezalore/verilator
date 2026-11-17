// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

#include "verilated.h"
#include "verilated_vcd_c.h"

#include VM_PREFIX_INCLUDE

#include <memory>

int main(int argc, char** argv) {
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    contextp->traceEverOn(true);
    const std::unique_ptr<VM_PREFIX> topp{new VM_PREFIX{contextp.get()}};
    const std::unique_ptr<VerilatedVcdC> tfp{new VerilatedVcdC};
    topp->trace(tfp.get(), 99);
    tfp->open(VL_STRINGIFY(TEST_OBJ_DIR) "/simx.vcd");

    topp->clk = 0;
    topp->eval();
    tfp->dump(contextp->time());
    // Dump only every 4th cycle, so the values in between are not traced
    for (int cyc = 1; cyc <= 12; ++cyc) {
        contextp->timeInc(5);
        topp->clk = 1;
        topp->eval();
        contextp->timeInc(5);
        topp->clk = 0;
        topp->eval();
        if (cyc % 4 == 0) tfp->dump(contextp->time());
    }

    tfp->close();
    topp->final();
    printf("*-* All Finished *-*\n");
    return 0;
}
