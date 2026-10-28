// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// An NBA with a zero delay is updated in the NBA region of the current time slot, with the other
// NBAs, in the order they executed (IEEE 1800-2023 4.9.4). So it needs no '#0' support, and is not
// warned about with '--no-sched-zero-delay' (ZERODLY).
module t;
  int x;
  initial begin
    x <= #0 1;
    x <= 2;
    `checkh(x, 0);
    @(x);
    `checkh($time, 0);
    `checkh(x, 2);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
