// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  // The loops below are not unrolled, as their bound is not a constant
  int n;
  initial n = 2;

  // NBAs in methods are committed together with the other NBAs of the same NBA region, also
  // through other methods, and through virtual calls
  bit clk;
  int a;
  int b;
  int c;
  bit [3:0] bits;
  event e;
  class Base;
    function void set_a2(int val);
      a <= val;
    endfunction
    function void set_a(int val);
      set_a2(val);
    endfunction
    virtual function void set_c(int val);
    endfunction
    function void set_bit(int i);
      bits[i] <= 1'b1;
    endfunction
    function void fire();
      ->>e;
    endfunction
  endclass
  class Derived extends Base;
    virtual function void set_c(int val);
      c <= val;
    endfunction
  endclass
  Base obj;
  initial begin
    Derived d;
    d = new;
    obj = d;
  end
  always @(posedge clk) begin
    obj.set_a(b + 1);
    obj.set_c(b + 1);
    b <= b + 1;
  end
  initial
    forever begin
      @(a or b or c);
      `checkh(a, b);
      `checkh(c, b);
    end
  initial begin
    #1 clk = 1;
    #1 clk = 0;
    #1 clk = 1;
    #1 `checkh(a, 2);
    `checkh(c, 2);
  end

  // Each call updates the bits its argument selected (IEEE 1800-2023 10.4.2)
  initial begin
    #1;
    for (int i = 0; i < n; ++i) obj.set_bit(i);
    #1 `checkh(bits, 4'h3);
  end

  // A nonblocking event trigger in a method fires in the NBA region
  initial begin
    bit fired;
    fork
      begin
        @(e);
        fired = 1;
      end
    join_none
    #1 obj.fire();
    #1 `checkh(fired, 1);
  end

  // So does one of an array element in a clocked process, selected when it executes
  event ea[2];
  int idx = 1;
  always @(posedge clk) ->>ea[idx];
  initial begin
    bit fired;
    fork
      begin
        @(ea[1]);
        fired = 1;
      end
    join_none
    #2 `checkh(fired, 1);
  end

  initial begin
    #5;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
