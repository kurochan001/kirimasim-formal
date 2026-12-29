# SPDX-License-Identifier: Apache-2.0
"""Check bounded CLI results at the assumption horizon using real processes."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / "target/release/kirimasim-formal"


class Boundaries(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.run_dir = self.base / "run"

    def check_run(self, top, source, code, status, last, depth=4):
        result = subprocess.run([EXE, top, str(depth), source, self.run_dir],
                                text=True, capture_output=True, timeout=45)
        self.assertEqual(result.returncode, code, result.stderr)
        report = json.loads((self.run_dir / "report.json").read_text())
        self.assertEqual(report["schema"], "kirimasim-formal/1")
        self.assertEqual(report["top"], top)
        self.assertEqual(report["depth"], depth)
        self.assertEqual(report["status"], status)
        self.assertEqual(report["assumption_depth_raw"], last)
        return report

    def check_counter(self, assume, assertion, last, sample=None, depth=4):
        source = self.base / "counter.sv"
        source.write_text(f"""module counter(input logic clk);
  logic [2:0] cnt = 0;
  always_ff @(posedge clk) cnt <= cnt + 3'd1;
  a: assume property (@(posedge clk) {assume});
  p: assert property (@(posedge clk) {assertion});
endmodule
""")
        complete = last == depth - 1
        report = self.check_run("counter", source, 0 if complete else 2,
                                "BOUNDED_SAFE" if complete else "INCONSISTENT", last, depth)
        self.assertEqual(report["assumptions"], ["a"])
        [prop] = report["properties"]
        self.assertEqual(prop["id"], "p")
        if sample is None:
            self.assertEqual(prop["status"], "BOUNDED_SAFE" if complete else "INCONCLUSIVE")
            self.assertNotIn("sample", prop)
            self.assertNotIn("vcd", prop)
            self.assertFalse((self.run_dir / "work/counter.p.vcd").exists())
        else:
            self.assertEqual(prop["status"], "FAILED")
            self.assertEqual(prop["sample"], sample)
            self.assertEqual(prop["vcd"], "work/counter.p.vcd")
            self.assertGreater((self.run_dir / prop["vcd"]).stat().st_size, 0)

    def test_initial_contradiction_has_no_witness(self):
        self.check_counter("1'b0", "cnt != 0", last=0)

    def test_only_frame_zero_legal_preserves_its_witness(self):
        self.check_counter("cnt == 0", "cnt != 0", last=0, sample=0)

    def test_frame_one_failure_survives_frame_three_conflict(self):
        self.check_counter("cnt < 3", "cnt != 1", last=2, sample=1)

    def test_missing_last_sample_cannot_prove_the_horizon(self):
        self.check_counter("cnt < 3", "cnt < 3", last=2)

    def test_one_shorter_horizon_is_legal(self):
        self.check_counter("cnt < 3", "cnt < 3", last=2, depth=3)

    def test_reg1_inventory_and_cover_trace(self):
        report = self.check_run("reg1", ROOT / "kirima/reg1.sv", 0, "BOUNDED_SAFE", 3)
        self.assertEqual(len(report["properties"]), 3)
        props = {p["id"]: p for p in report["properties"]}
        self.assertEqual({name: p["status"] for name, p in props.items()},
                         {"ap_clear": "BOUNDED_SAFE", "ap_capture": "BOUNDED_SAFE",
                          "cp_one": "COVERED"})
        cover = props["cp_one"]
        self.assertIn(cover["sample"], range(4))
        self.assertEqual(cover["vcd"], "work/reg1.cp_one.vcd")
        self.assertGreater((self.run_dir / cover["vcd"]).stat().st_size, 0)

    def test_unsupported_generate_expressions_cannot_report_safe(self):
        source = self.base / "dut.sv"
        assign = "begin : g always_ff @(posedge clk) q <= 1; end"
        for i, statement in enumerate([
            "if (N inside {2, 3}) " + assign,
            "if (N inside {[1:3]}) " + assign,
            "if (!(N inside {5, 6})) " + assign,
            "if (3'(N) ==? 3'b01?) " + assign,
            "if (3'(N) !=? 3'b00?) " + assign,
            "case (N inside {2, 3}) 1: " + assign + " endcase",
            "case (1) N inside {2, 3}: " + assign + " endcase",
            "if (N == 0) begin : z end else if (N inside {2}) " + assign,
            "`define MATCH(x) (x inside {2, 3})\nif (`MATCH(N)) " + assign,
            "for (genvar i = 0; i inside {0}; ++i) " + assign,
        ]):
            with self.subTest(statement=statement):
                source.write_text(f"""module dut #(parameter int N = 2) (input logic clk);
  logic q = 0;
  {statement}
  ap_low: assert property (@(posedge clk) !q);
endmodule
""")
                out = self.base / f"run-{i}"
                result = subprocess.run([EXE, "dut", "5", source, out], timeout=45,
                                        text=True, capture_output=True)
                self.assertEqual(result.returncode, 2, result)
                self.assertIn("generate", result.stderr)
                self.assertFalse((out / "report.json").exists())

    def test_generate_guard_allows_ordinary_inside_and_explicit_comparison(self):
        source = self.base / "dut.sv"
        source.write_text("""module dut #(parameter int N = 2) (input logic clk);
  logic q = 0;
  wire sel;
  // N inside {2, 3} and ==? here are comments.
  case (N) 2: assign sel = N inside {2, 3}; default: assign sel = 0; endcase
  if (N == 2 || N == 3) begin : g
    always_ff @(posedge clk) q <= sel;
  end
  ap_low: assert property (@(posedge clk) !q);
endmodule
""")
        report = self.check_run("dut", source, 1, "FAILED", 4, depth=5)
        self.assertEqual(report["properties"][0]["sample"], 1)

    def test_generated_goals_keep_their_scopes_and_traces(self):
        source = self.base / "dut.sv"
        source.write_text("""module dut(input logic clk, x);
  cp_one: cover property (@(posedge clk) x);
  for (genvar k = 2; k < 4; k++) begin : counts
    a: assume property (@(posedge clk) 1'b1);
    ap: assert property (@(posedge clk) x == (k == 3));
    cp: cover property (@(posedge clk) x == (k == 2));
  end
endmodule
""")
        report = self.check_run("dut", source, 1, "FAILED", 3)
        self.assertCountEqual(report["assumptions"], ["counts[2].a", "counts[3].a"])
        props = {p["id"]: p for p in report["properties"]}
        self.assertEqual(len(props), 5)
        self.assertEqual(props["cp_one"]["status"], "COVERED")
        for index in [2, 3]:
            for label, status in [("ap", "FAILED"), ("cp", "COVERED")]:
                prop = props[f"counts[{index}].{label}"]
                self.assertEqual(prop["status"], status)
                self.assertEqual(prop["vcd"], f"work/dut.counts_{index}_.{label}.vcd")
                self.assertGreater((self.run_dir / prop["vcd"]).stat().st_size, 0)

    def test_colliding_witness_names_cannot_share_evidence(self):
        source = self.base / "dut.sv"
        source.write_text("""module dut(input logic clk, x);
  for (genvar k = 2; k < 3; k++) begin : counts
    cp: cover property (@(posedge clk) x);
  end
  if (1) begin : counts_2_
    cp: cover property (@(posedge clk) !x);
  end
endmodule
""")
        result = subprocess.run([EXE, "dut", "4", source, self.run_dir],
                                text=True, capture_output=True, timeout=45)
        self.assertEqual(result.returncode, 3, result)
        self.assertIn("VCD", result.stderr)
        self.assertFalse((self.run_dir / "report.json").exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)
