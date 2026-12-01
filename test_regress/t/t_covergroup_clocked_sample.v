// DESCRIPTION: Verilator: Test covergroup clocked (automatic) sampling
// Tests --no-timing (default) mode; see t_covergroup_auto_sample_timing for --timing variant.
// This file ONLY is placed into the Public Domain, for any use, without warranty.
// SPDX-FileCopyrightText: 2025 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input clk
);

  logic [1:0] data;

  // Covergroup with automatic sampling on posedge clk
  covergroup cg @(posedge clk);
    cp_data: coverpoint data {
      bins zero = {2'b00}; bins one = {2'b01}; bins two = {2'b10}; bins three = {2'b11};
    }
  endgroup

  cg cg_inst = new;

  // Covergroup sampled when an event is triggered
  event ev;
  covergroup cg_ev @(ev);
    cp_data: coverpoint data {
      bins zero = {2'b00}; bins one = {2'b01}; bins two = {2'b10}; bins three = {2'b11};
    }
  endgroup

  cg_ev cg_ev_inst = new;

  // Static instances in a task and in a class, sampled like cg_inst
  covergroup cg_task @(posedge clk);
    cp_data: coverpoint data {
      bins zero = {2'b00}; bins one = {2'b01}; bins two = {2'b10}; bins three = {2'b11};
    }
  endgroup

  task static_task;
    static cg_task cg_task_inst = new;
  endtask

  covergroup cg_class @(posedge clk);
    cp_data: coverpoint data {
      bins zero = {2'b00}; bins one = {2'b01}; bins two = {2'b10}; bins three = {2'b11};
    }
  endgroup

  class Holder;
    static cg_class inst = new;
  endclass

  int cyc = 0;

  always @(posedge clk) begin
    cyc <= cyc + 1;

    // cg_ev sees 'data' from the previous cycle, so samples 'one', then 'two'
    if (cyc == 2 || cyc == 3) ->ev;

    case (cyc)
      0: data <= 2'b00;
      1: data <= 2'b01;
      2: data <= 2'b10;
      3: data <= 2'b11;
      4: begin
        // Referenced, or Holder would be removed as unused
        if (Holder::inst == null) $stop;
        $write("*-* All Finished *-*\n");
        $finish;
      end
    endcase

    // NOTE: NO manual .sample() call - relying on automatic sampling!
  end
endmodule
