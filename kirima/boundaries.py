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


if __name__ == "__main__":
    unittest.main(verbosity=2)
