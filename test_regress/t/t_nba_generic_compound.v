// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// verilog_format: off
`define stop $stop
`define checkh(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got='h%x exp='h%x\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
`define checks(gotv,expv) do if ((gotv) != (expv)) begin $write("%%Error: %s:%0d:  got='%s' exp='%s'\n", `__FILE__,`__LINE__, (gotv), (expv)); `stop; end while(0);
// verilog_format: on

module t;
  // The loops below are not unrolled, as their bound is not a constant
  int n;
  initial n = 4;

  bit clk;
  initial begin
    #1 clk = 1;
    #1 clk = 0;
  end

  // NBAs to an array with compound elements in a loop
  class Cls;
  endclass
  Cls obj;
  initial obj = new;
  Cls handles[4];
  always @(posedge clk) begin
    for (int i = 0; i < n; ++i) handles[i] <= obj;
  end
  initial begin
    #2;
    for (int i = 0; i < 4; ++i) if (handles[i] != obj) `stop;
  end

  // Also of unpacked structs, and not in a loop, and to the whole array
  typedef struct {
    int a;
    int b;
  } pair_t;
  pair_t pairs[4];
  pair_t pairs2[4];
  always @(posedge clk) begin
    for (int i = 0; i < n; ++i) pairs[i].a <= i + 1;
    pairs2[1].b <= 5;
  end
  initial begin
    #2;
    for (int i = 0; i < 4; ++i) `checkd(pairs[i].a, i + 1);
    `checkd(pairs2[1].b, 5);
  end
  pair_t mem[2];
  always @(posedge clk) begin
    mem <= '{default: '{a: 1, b: 2}};
    mem[0].b <= 3;
  end
  initial begin
    #2;
    `checkd(mem[0].a, 1);
    `checkd(mem[0].b, 3);
    `checkd(mem[1].b, 2);
  end

  // Also of a member of an unpacked struct or union, and of whole dynamically sized variables
  pair_t pair;
  typedef union {
    int a;
    int b;
  } union_t;
  union_t u;
  int q[$];
  int aa[int];
  int aasrc[int];
  initial aasrc[3] = 30;
  always @(posedge clk) begin
    pair.b <= 7;
    `checkd(pair.b, 0);
    u.a <= 8;
    q <= {1, 2};
    aa <= aasrc;
  end
  initial begin
    #2;
    `checkd(pair.b, 7);
    `checkd(u.a, 8);
    `checkd(q.size(), 2);
    `checkd(q[1], 2);
    `checkd(aa.size(), 1);
    `checkd(aa[3], 30);
  end

  // A character of a string member is the one its index selected when the NBA executed
  typedef struct {
    string s;
    int k;
  } str_t;
  str_t st;
  initial st.s = "ab";
  int sidx;
  always @(posedge clk) begin
    st.s[sidx] <= "X";
    sidx = 1;
  end
  initial #2 `checks(st.s, "Xb");

  // Blocking assignments to other members of an unpacked struct are fine
  pair_t mixed;
  always @* mixed.a = n;
  always @(posedge clk) mixed.b <= mixed.a + 1;
  initial begin
    #2;
    `checkd(mixed.a, 4);
    `checkd(mixed.b, 5);
  end

  initial begin
    #3;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
