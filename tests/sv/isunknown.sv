// Under `strict_isunknown on`, SVA `$isunknown` is rejected in 2-state mode
// (by default, SVA-only `$isunknown` lowers as 1'b0 with a diagnostic note).
//% set_lowering strict_isunknown on
//% clock clk
//% assert -name a_known {!$isunknown(d)}
//= a_known error
module isunknown(input logic clk, input logic [3:0] d);
  wire unused = clk;
endmodule
