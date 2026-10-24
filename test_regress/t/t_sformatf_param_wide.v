// DESCRIPTION: Verilator: Verilog Test module
//
// This file ONLY is placed under the Creative Commons Public Domain.
// SPDX-FileCopyrightText: 2026 Wilson Snyder
// SPDX-License-Identifier: CC0-1.0

module t #(
    parameter int W = 1,
    parameter string EXPECTED = ""
);
  localparam logic [W-1:0] P = '1;
  // Formatted in decimal while elaborating
  localparam string S = $sformatf("%0d", P);
  if (S != EXPECTED) $error("Got '%s', expected '%s'", S, EXPECTED);
endmodule
