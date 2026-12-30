"""Cross-check the S11 table, finite calculation and Lean data after lake build."""
from __future__ import annotations

from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
import runpy
import unittest

from verify import ROOT, run

PAPER = ROOT.parent / "paper"


def read_table(tex: str) -> list[list[Fraction]]:
    """Accept only the ten rows of six exact numbers in the labelled table."""
    label = r"\label{sm:depth-parameters}"
    if tex.count(label) != 1:
        raise ValueError("Expected exactly one S11 parameter table")
    block = tex.split(label, 1)[1].split(r"\end{table}", 1)[0]
    if block.count(r"\midrule") != 1 or block.count(r"\bottomrule") != 1:
        raise ValueError("Unexpected S11 table delimiters")
    block = block.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    rows = []
    for line in block.split(r"\\"):
        if line.strip():
            cells = line.replace(r"\,", "").replace("$", "").split("&")
            rows.append([Fraction(v.strip()) for v in cells])
    if len(rows) != 10 or any(len(row) != 6 for row in rows):
        raise ValueError("Expected ten S11 bands with six columns")
    return rows


def literal(value: Fraction) -> str:
    """Only integer literals from parsed rationals enter the Lean input."""
    return f"({value.numerator} / {value.denominator} : ℚ)"


def baseline(t: int, phases, pressure, side: int, kappa: Fraction) -> Fraction:
    """Iterate one pair at a time, independently of the closed Lean formula."""
    left = (t - 2) // 2
    y = Fraction(361, 1000) * side**2
    for code, steps in phases:
        theta = Fraction(code, 1000)
        for _ in range(min(steps, left)):
            y = (theta * y + 2 * kappa * pressure[code]) / (theta + 2 * kappa)
            left -= 1
    if left or t < 2 or t % 2:
        raise ValueError("Invalid even stopping time")
    return y


class DepthChecks(unittest.TestCase):
    def test_incomplete_table_rejected(self):
        tex = (PAPER / "SM.tex").read_text(encoding="utf-8")
        first = tex.index(r"\midrule", tex.index(r"\label{sm:depth-parameters}"))
        lines = tex[first:].splitlines()
        with self.assertRaisesRegex(ValueError, "ten S11 bands"):
            read_table(tex[:first] + "\n".join([lines[0], *lines[2:]]))

    def test_exact_lean_data(self):
        rows = read_table((PAPER / "SM.tex").read_text(encoding="utf-8"))
        script = runpy.run_path(str(PAPER / "verify_depth_550.py"))
        with redirect_stdout(StringIO()):
            pressure = script["count_and_pressure"]()
            script["end_to_end"](pressure)
        self.assertEqual(len(pressure), 6)
        self.assertEqual(len(script["TABLE"]), len(rows))
        checks = ["import Paper.DepthNumbers", "open Paper.DepthNumbers"]

        def check(expr: str, value: Fraction) -> None:
            checks.append(f"example : {expr} = {literal(value)} := by decide +kernel")

        check("κ", script["KAP"])
        for code, q in pressure.items():
            check(f"pressure {literal(Fraction(code, 1000))}", q)
        for index, (row, source) in enumerate(zip(rows, script["TABLE"]), 1):
            a, slope, t, lower = source
            self.assertEqual([row[j] for j in (0, 1, 2, 5)],
                             [a, Fraction(slope, 100), t, Fraction(lower, 1000)])
            for field, value in zip(("a", "p", "τ", "Y", "C", "Δ"), row):
                check(f"((table .b{index}).{field} : ℚ)", value)
        for t in [r[2] for r in script["TABLE"]] + [486]:
            y = baseline(t, script["PHASE"], pressure, script["SIDE"], script["KAP"])
            check(f"baseline {t}", y)
        self.assertEqual(len(checks) - 2, 78)
        self.assertEqual(run(["lean", "-DwarningAsError=true", "--stdin"],
                             stdin="\n".join(checks) + "\n"), "")


if __name__ == "__main__":
    unittest.main()
