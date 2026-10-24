// DESCRIPTION: Verilator: Loop invariant expressions of rerolled loops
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
  int a;
  int b;
  int c;
  int sel;
  int out1[16];
  int out2[16];
  int out3[16];
  int out4[16];

  initial begin
    // Not hoisted: a different value each time it is evaluated
    for (int i = 0; i < 16; ++i) in[i] = $urandom;
    for (int i = 1; i < 16; ++i) `checkd(in[i] != in[0], 1'b1);
    a = $urandom;
    b = $urandom | 1;
    c = $urandom;
    sel = $urandom;
    // Hoisted: the invariant operand, evaluated on every iteration
    for (int i = 0; i < 16; ++i) out1[i] = in[i] + ((a * b) ^ c);
    for (int i = 0; i < 16; ++i) `checkd(out1[i], in[i] + ((a * b) ^ c));
    // Hoisted: the whole invariant right hand side
    for (int i = 0; i < 16; ++i) out2[i] = a - b;
    for (int i = 0; i < 16; ++i) `checkd(out2[i], a - b);
    // Not hoisted: only evaluated when the condition holds
    for (int i = 0; i < 16; ++i) out3[i] = sel[i] ? a / b : in[i];
    for (int i = 0; i < 16; ++i) `checkd(out3[i], sel[i] ? a / b : in[i]);
    // Not hoisted: reads an array written in the loop
    out4[0] = c;
    for (int i = 1; i < 16; ++i) out4[i] = out4[0] ^ a;
    for (int i = 1; i < 16; ++i) `checkd(out4[i], c ^ a);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
