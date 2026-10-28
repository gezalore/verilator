// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

// An NBA made after resuming from a '#0' is committed in the same time slot
module t;
  int x;
  always begin
    #0;
    x <= 4;
    #1 `checkh(x, 4);
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
