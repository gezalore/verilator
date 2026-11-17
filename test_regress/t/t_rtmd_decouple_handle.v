// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

// Writes through virtual interface and class handles are needed by the
// simulation, so the logic they depend on runs even when tracing is off, though
// it also computes variables only read by the run time model descriptors.

`define stop $stop
`define checkd(gotv,expv) do if ((gotv) !== (expv)) begin $write("%%Error: %s:%0d:  got=%0d exp=%0d (%s !== %s)\n", `__FILE__,`__LINE__, (gotv), (expv), `"gotv`", `"expv`"); `stop; end while(0);

interface ifc;
  int seqValue;
  int combValue;
endinterface

class Cls;
  int seqValue;
  int combValue;
endclass

module t (
    input clk
);
  ifc i ();
  virtual ifc vif = i;
  Cls obj = new;

  int cyc = 0;
  always @(posedge clk) cyc <= cyc + 1;

  // Stateful logic writing through the handles, and 'seqCnt', otherwise only
  // read by the descriptors
  int seqCnt = 0;
  always @(posedge clk) begin
    seqCnt <= seqCnt + 1;
    vif.seqValue = seqCnt + 1;
    obj.seqValue = seqCnt + 1;
  end

  // Combinational logic computing 'combDbg', otherwise only read by the
  // descriptors, which logic writing through the handles reads
  int combDbg;
  always_comb combDbg = cyc + 1;
  always_comb begin
    vif.combValue = combDbg;
    obj.combValue = combDbg;
  end

  always @(negedge clk) begin
    `checkd(i.seqValue, cyc);
    `checkd(obj.seqValue, cyc);
    `checkd(i.combValue, cyc + 1);
    `checkd(obj.combValue, cyc + 1);
    if (cyc == 10) begin
      $write("*-* All Finished *-*\n");
      $finish;
    end
  end
endmodule
