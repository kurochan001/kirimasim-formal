// SPDX-License-Identifier: Apache-2.0
module reg1(input logic clk, x, output logic q);
  always_ff @(posedge clk) q <= x;
  ap_capture: assert property (@(posedge clk) x |=> q);
  ap_clear: assert property (@(posedge clk) !x |=> !q);
  cp_one: cover property (@(posedge clk) x && q);
endmodule
