// DESCRIPTION: Verilator: Rerolling runs of blocks of several statements
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);
// verilog_format: on

module t;
  int in[16];
  int x[16];
  int y[16];

  initial begin
    for (int i = 0; i < 16; ++i) in[i] = $urandom;
    // Unrolled into alternating statements, rerolled into one loop of both
    for (int i = 0; i < 16; ++i) begin
      x[i] = in[i] + 1;
      y[15 - i] = in[i] ^ 3;
    end
    for (int i = 0; i < 16; ++i) begin
      `checkd(x[i], in[i] + 1);
      `checkd(y[15 - i], in[i] ^ 3);
    end
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
