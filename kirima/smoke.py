# SPDX-License-Identifier: Apache-2.0
"""End-to-end regression for the two adjacent CLI executables."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

exe = Path(sys.argv[1] if len(sys.argv)>1 else "target/release/kirimasim-formal").resolve()
prefix = """module reg1(input logic clk, x);
  logic q;
  always_ff @(posedge clk) q <= x;
"""
good = "  p: assert property (@(posedge clk) x |=> q);\n"
bad = "  p: assert property (@(posedge clk) x |=> !q);\n"
impossible = """  a: assume property (@(posedge clk) x);
  b: assume property (@(posedge clk) !x);
"""
blocked = """  a: assume property (@(posedge clk) !x);
  c: cover property (@(posedge clk) x);
"""
cases = [(good, 0, "BOUNDED_SAFE"), (bad, 1, "FAILED"), (good+impossible, 2, "INCONSISTENT"),
         (good+blocked, 4, "INCONCLUSIVE"), ("", 2, None)]
with tempfile.TemporaryDirectory() as temp:
    base = Path(temp)
    source = base/"one file.sv"
    for i, (text, code, expected) in enumerate(cases):
        source.write_text(prefix+text+"endmodule\n")
        target = base/str(i)
        p = subprocess.run([exe, "reg1", "3", source, target], capture_output=True, text=True, timeout=45)
        if p.returncode != code:
            raise RuntimeError((i, p.returncode, p.stdout, p.stderr))
        if expected:
            report = json.loads((target/"report.json").read_text())
            if report["status"] != expected:
                raise RuntimeError(report)
            if expected == "FAILED" and report["properties"][0]["sample"] != 1:
                raise RuntimeError(report)
    for top,depth,path in [("reg1", "3", base/"0"), ("reg1", "1", base/"new"), ("a;exit","3",base/"new")]:
        if subprocess.run([exe,top,depth,source,path], capture_output=True, timeout=5).returncode != 2:
            raise RuntimeError((top,depth,path))
print("8 fork CLI checks passed")
