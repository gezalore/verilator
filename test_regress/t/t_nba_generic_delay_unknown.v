// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// An NBA with a delay unknown at compile time needs no '#0' support, also if the delay is zero,
// so it is not warned about (ZERODLY)
module t;
  int d = 0;
  int x;
  initial begin
    x <= #d 1;
    x <= 2;
    @(x);
    `checkh($time, 0);
    `checkh(x, 2);
    d = 3;
    x <= #d 3;
    @(x);
    `checkh($time, 3);
    `checkh(x, 3);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
