"""Regression tests for repository S9–S10 and arXiv S10–S11 calculations."""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "lean" / "empirical"))
import cuts_check as cuts
import patch_checks as pins


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.geometry = cuts.read("exp3b_col_sweep_cuts.json")
        cls.timing = cuts.read("exp8a_runtime_v100.json")["records"]
        cls.text = (ROOT / "paper" / "SM.tex").read_text()

    def test_table(self):
        cuts.check_table(self.text, self.geometry, self.timing)
        for original in ("52.6", "62.8", "78.1"):
            changed = self.text.replace(original, "99.9")
            with self.subTest(original=original), self.assertRaisesRegex(ValueError, "caption"):
                cuts.check_table(changed, self.geometry, self.timing)

    def test_timing_cap(self):
        copy = [dict(v) for v in self.timing]
        row = next(v for v in copy if v["row_regime"] == "interior_bulk"
                   and v["site_gpu_time_ms"] is None)
        row["site_gpu_time_ms"] = 0
        with self.assertRaisesRegex(ValueError, "cap"):
            cuts.check_table(self.text, self.geometry, copy)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            cuts.check_table(self.text, self.geometry + [self.geometry[0]], self.timing)

    def test_odd_sides(self):
        for side in (7, 9, 11, 17, 23):
            points = [(4, 1), (4, 2), (4, 3), (6, 1), (6, 2), (8, 1)]
            self.assertEqual([cuts.width(side, d, w, side-1) for d, w in points],
                             [12, 20, 20, 20, 32, 32])

    def test_four_cycles(self):
        ref = json.loads(pins.REFERENCE.read_text(), parse_float=Fraction)
        source = (pins.TABLES / "NewHardwareScores.lean").read_text()
        pins.check_four_cycles(ref, source)
        # Neither perturbation of the first row changes the rounded mean.
        # Swapping two factors even leaves every product exactly unchanged.
        a, b = "10264188822832905", "13109535780073829"
        for name, old, new in (
            ("scale", "10^16", "10^15"),
            ("scores", a, str(int(a) - 1)),
            ("scores", f"{a}, {b}", f"{b}, {a}"),
            ("format", a, "0 + " + a),
        ):
            with self.subTest(case=new), self.assertRaisesRegex(ValueError, "four-cycle " + name):
                pins.check_four_cycles(ref, source.replace(old, new))

    def test_scores(self):
        pins.verified()
        hw = (pins.TABLES / "ReviewIterateHardware.lean").read_text()
        rounded = (pins.TABLES / "EmpiricalWeakRoundingData.lean").read_text()
        ref = json.loads(pins.REFERENCE.read_text(), parse_float=Fraction)
        with self.assertRaisesRegex(ValueError, "intactHi"):
            pins.check_hardware(ref, hw, rounded.replace("609612228631", "609612228630"))
        with self.assertRaisesRegex(ValueError, "measured"):
            pins.check_hardware(ref, hw.replace("210132654291", "210132654290"), rounded)
        del ref["devices"]["31"]["records"]["12"]["1"]
        with self.assertRaisesRegex(ValueError, "instance"):
            pins.check_hardware(ref, hw, rounded)


if __name__ == "__main__":
    unittest.main()
