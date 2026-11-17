// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Combinational logic inferring a latch holds state, so it runs with the
// simulation even if only the run time model descriptors read it. The C++ main
// dumps every 4th cycle, so the latch is only enabled between dumps.

module t (
    input clk
);
  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  // Only read by the descriptors, latches 'cyc * 10' while 'cyc' is 3
  int latched = 0;
  // verilator lint_off LATCH
  always @* if (cyc == 3) latched = cyc * 10;
  // verilator lint_on LATCH
endmodule
