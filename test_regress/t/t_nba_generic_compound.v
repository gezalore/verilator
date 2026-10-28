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
    for (int i = 0; i < 4; ++i) if (handles[i] != obj) $stop;
  end

  // Also of unpacked structs, and not in a loop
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
    for (int i = 0; i < 4; ++i) `checkh(pairs[i].a, i + 1);
    `checkh(pairs2[1].b, 5);
  end

  // Also of a member of an unpacked struct, and of whole dynamically sized variables
  pair_t pair;
  int q[$];
  int aa[int];
  int aasrc[int];
  initial aasrc[3] = 30;
  always @(posedge clk) begin
    pair.b <= 7;
    q <= {1, 2};
    aa <= aasrc;
  end
  initial begin
    #2;
    `checkh(pair.b, 7);
    `checkh(q.size(), 2);
    `checkh(q[1], 2);
    `checkh(aa.size(), 1);
    `checkh(aa[3], 30);
  end

  // Blocking assignments to other members of an unpacked struct are fine
  pair_t mixed;
  always_comb mixed.a = n;
  always @(posedge clk) mixed.b <= mixed.a + 1;
  initial begin
    #2;
    `checkh(mixed.a, 4);
    `checkh(mixed.b, 5);
  end

  initial begin
    #3;
    $write("*-* All Finished *-*\n");
    $finish;
  end
endmodule
