// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface Ifc;
  int x;
endinterface

module t;
  // An NBA through a virtual interface updates the instance it selected when it executed
  Ifc a ();
  Ifc b ();
  initial begin
    virtual Ifc vif;
    #1;
    vif = a;
    vif.x <= 1;
    vif = b;
    #1 `checkh(a.x, 1);
    `checkh(b.x, 0);
  end

  // Likewise through a class handle
  class Cls;
    int y;
    function void set_y(int v);
      y <= v;
    endfunction
  endclass
  initial begin
    Cls obj;
    Cls keep;
    obj = new;
    keep = obj;
    #1;
    obj.y <= 1;
    obj = new;
    #1 `checkh(keep.y, 1);
    `checkh(obj.y, 0);
  end

  // NBAs through different handles to the same object are made in the order they execute, also in
  // a method (IEEE 1800-2023 4.6)
  initial begin
    Cls p;
    Cls q;
    p = new;
    q = p;
    #1;
    p.y <= 1;
    q.set_y(2);
    #1 `checkh(p.y, 2);
  end

  // So are an NBA through a virtual interface, and one directly to the same member
  bit clk;
  Ifc c ();
  virtual Ifc cvif;
  initial cvif = c;
  always @(posedge clk) begin
    cvif.x <= 3;
    c.x <= 4;
  end
  initial begin
    #1 clk = 1;
    #1 `checkh(c.x, 4);
  end

  initial begin
    #5;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
