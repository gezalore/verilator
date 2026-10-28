// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t (
    input a,
    output logic b
);
  class Cls;
    function void set(logic v);
      b <= v;
    endfunction
  endclass
  Cls obj = new;
  always_comb obj.set(a);
endmodule
