// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

interface Ifc;
  int x;
endinterface

interface IfcTask;
  int x;
  task set(int v);
    x <= v;
  endtask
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
    `checkh(c.x, 0);
    c.x <= 4;
  end
  initial begin
    #1 clk = 1;
    #1 `checkh(c.x, 4);
  end
  Ifc d ();
  virtual Ifc dvif;
  initial dvif = d;
  always @(posedge clk) begin
    d.x <= 4;
    dvif.x <= 3;
  end
  initial #2 `checkh(d.x, 3);

  // Also an NBA in a method of an interface called through a virtual interface
  IfcTask p ();
  IfcTask q ();
  virtual IfcTask qvif;
  initial qvif = q;
  always @(posedge clk) begin
    p.x <= 4;
    q.x <= 5;
  end
  initial begin
    #2 `checkh(p.x, 4);
    `checkh(q.x, 5);
    qvif.set(6);
    #1 `checkh(q.x, 6);
  end

  // A clocked process reading a member updated through a virtual interface reads it before the
  // update, also if not updated directly
  Ifc r ();
  virtual Ifc rvif;
  initial rvif = r;
  always @(posedge clk) rvif.x <= 7;
  int rx;
  always @(posedge clk) rx <= r.x;
  initial #2 `checkh(rx, 0);

  // An NBA to a character of a string member updates the character its index selected when it
  // executed
  class Str;
    string s = "ab";
  endclass
  Str sobj = new;
  int sidx;
  always @(posedge clk) begin
    sobj.s[sidx] <= "X";
    `checks(sobj.s, "ab");
    sidx = 1;
  end
  initial #2 `checks(sobj.s, "Xb");

  initial begin
    #5;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
