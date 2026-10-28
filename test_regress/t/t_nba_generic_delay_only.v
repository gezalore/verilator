// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// The only delays are of NBAs, yet time advances to when they are due
module t;
  int x;
  initial begin
    x <= #5 2;
    x <= #3 1;
  end
  bit done;
  initial begin
    @(x);
    `checkh($time, 3);
    `checkh(x, 1);
    @(x);
    `checkh($time, 5);
    `checkh(x, 2);
    done = 1;
  end
  final begin
    `checkh(done, 1);
    $write("*-* All Finished *-*\n");
  end
endmodule
