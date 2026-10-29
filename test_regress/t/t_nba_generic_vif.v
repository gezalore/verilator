// DESCRIPTION: Verilator: NBAs through virtual interfaces update the members after clocked
// processes read them directly, also with threads
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface bus;
  int x;
  int z;
endinterface

// Some work, so the processes run in several threads
function automatic int work(int seed);
  int a = seed;
  for (int i = 0; i < 300; ++i) a = a * 1103515245 + 12345 + i;
  return a;
endfunction

module t;
  bit clk;
  int cyc;
  always #5 clk = ~clk;

  bus a0 ();
  bus a1 ();
  virtual bus w0 = a0;
  virtual bus w1 = a1;

  int acc;
  always @(posedge clk) begin
    acc <= work(acc);
    cyc <= cyc + 1;
    w0.x <= cyc;
    w1.x <= cyc + 100;
  end
  // From a process that can suspend
  initial
    forever begin
      @(posedge clk);
      w1.z <= cyc;
    end

  // Clocked processes reading the members directly, before the NBA updates
  int acc0;
  int seen0_x;
  always @(posedge clk) begin
    acc0 <= work(acc0 + 1);
    seen0_x <= a0.x;
  end
  int acc1;
  int seen1_x;
  int seen1_z;
  always @(posedge clk) begin
    acc1 <= work(acc1 + 2);
    seen1_x <= a1.x;
    seen1_z <= a1.z;
  end
  // Combinational logic reading a member directly, after the NBA updates
  int comb_x;
  assign comb_x = a1.x;

  always @(negedge clk) begin
    if (cyc >= 2) begin
      `checkd(seen0_x, cyc - 2);
      `checkd(seen1_x, cyc - 2 + 100);
      `checkd(seen1_z, cyc - 2);
      `checkd(comb_x, cyc - 1 + 100);
    end
    if (cyc == 20) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
