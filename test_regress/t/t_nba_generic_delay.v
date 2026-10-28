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
  // An NBA with a delay through a virtual interface updates the instance it selected when it
  // executed (IEEE 1800-2023 10.4.2)
  Ifc a ();
  Ifc b ();
  initial begin
    virtual Ifc vif;
    vif = a;
    vif.x <= #2 1;
    vif = b;
    #3 `checkh(a.x, 1);
    `checkh(b.x, 0);
  end

  // Likewise through a class handle, also in a method
  class Cls;
    int y;
    task set_later(int v);
      y <= #1 v;
    endtask
  endclass
  initial begin
    Cls obj;
    Cls keep;
    Cls keep2;
    obj = new;
    keep = obj;
    obj.y <= #1 3;
    obj = new;
    keep2 = obj;
    obj.set_later(4);
    obj = new;
    #2 `checkh(keep.y, 3);
    `checkh(keep2.y, 4);
  end

  // Updates due in a time slot are made before those of NBAs executed in it, as they executed
  // earlier, and in the order they were scheduled otherwise (IEEE 1800-2023 4.6)
  int x;
  initial #1 x <= 2;
  initial x <= #1 1;
  initial #2 `checkh(x, 2);
  int w;
  initial begin
    w <= #2 1;
    w <= #1 2;
    #1 `checkh(w, 0);
    #1 `checkh(w, 2);
    #1 `checkh(w, 1);
  end

  // The delay is evaluated once, when the NBA executes
  int calls;
  function int one();
    ++calls;
    return 1;
  endfunction
  int u;
  initial begin
    u <= #(one()) 5;
    `checkh(calls, 1);
    #2 `checkh(u, 5);
    `checkh(calls, 1);
  end

  initial begin
    #5;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
