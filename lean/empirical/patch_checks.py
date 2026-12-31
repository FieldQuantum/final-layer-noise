#!/usr/bin/env python3
"""Exact patch data checks for repository S9 and arXiv S10."""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
import math
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
TABLES = HERE.parent / "Paper"
REFERENCE = HERE / "patch_reference.json"
SHA = "3a019829a96b3008d662b330cddf6b82ff91111a41820ddb6887a0d97e37ea58"
DEPTHS = {31: [12, 16, 20, 24, 28, 32],
          83: [12, *range(16, 33, 2)], 67: list(range(8, 41, 4))}
TICK = 10**12


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def vector(source, name):
    pattern = r"^def " + name + r" : Fin (\d+) → ℕ :=\s*!\[([\d,\s]+)\]"
    matches = re.findall(pattern, source, re.MULTILINE)
    check(len(matches) == 1, f"missing or duplicate {name}")
    num, raw = matches[0]
    values = list(map(int, raw.split(",")))
    check(len(values) == int(num), f"length of {name}")
    return values


def mean_product(batch, field):
    return sum(math.prod(row[field] for row in patches)
               for patches in batch.values()) / Fraction(20)


def check_hardware(obj, hardware, rounded):
    check(obj["fields"] == ["hardware", "ideal_self", "window", "patch_tv", "weak_lo", "weak_hi"],
          "wrong score columns")
    check(set(obj["devices"]) == {"31", "83", "67"}, "device names")
    check(set(obj["sha256"]) == {"U31.part", "U83.part", "U6head.part", "U6idle.part",
                                 "U7a.part", "U7b.part", "U7c.part", "n67_patches3.zip"},
          "wrong input names")
    check("def scale : ℕ := 10^12" in rounded, "unexpected scale")
    total = 0
    for n, depths in DEPTHS.items():
        scores = vector(hardware, "scores" + str(n))
        axis = vector(hardware, {31: "ustc", 83: "ustc83", 67: "sycamore"}[n])
        check(len(scores) == len(axis) and axis == depths, f"cycle counts at {n}")
        bounds = {key: vector(rounded, key + str(n))
                  for key in ("weakLo", "weakHi", "intactLo", "intactHi")}
        check(all(len(v) == len(axis) for v in bounds.values()), f"bound dimensions at {n}")
        rows = {int(d): row for d, row in obj["devices"][str(n)]["records"].items()}
        check(set(rows) == set(axis) | ({4} if n == 67 else set()), "saved cycle counts")
        for d, batch in rows.items():
            where = f"{n} qubits and depth {d}"
            check(set(batch) == set(map(str, range(20))), f"instance index at {where}")
            minima, maxima = [], []
            for patches in batch.values():
                check(len(patches) == (3 if n == 67 else 4), f"patch count at {where}")
                for p in patches:
                    total += 1
                    check(len(p) == 6 and all(isinstance(x, (Fraction, int)) for x in p)
                          and p[4] <= p[5] and 0 <= p[3] <= 1, f"invalid scores at {where}")
                corners = [math.prod(t) for t in product(*(p[4:] for p in patches))]
                minima.append(min(corners))
                maxima.append(max(corners))
            if d == 4:
                check(round(mean_product(batch, 1)*100) == 347, "excluded ideal product")
                continue
            index = axis.index(d)
            check(2*abs(TICK*mean_product(batch, 0) - scores[index]) <= 1,
                  f"measured score at {where}")
            x = mean_product(batch, 2)*TICK
            directed = {"weakLo": math.floor(sum(minima)*TICK/Fraction(20)),
                        "weakHi": math.ceil(sum(maxima)*TICK/Fraction(20)),
                        "intactLo": math.floor(x), "intactHi": math.ceil(x)}
            for key, value in directed.items():
                check(value == bounds[key][index], f"{key} at {where}")
    check(total == 1880, "incomplete patch inventory")
    return total


def check_four_cycles(obj, source):
    """Compare every ideal self score, retaining circuit and patch order."""
    check(re.findall(r"^def scale : ℕ := (.+)$", source, re.M) == ["10^16"],
          "four-cycle scale")
    tables = re.findall(r"^def fourCycles : List \(ℕ × ℕ × ℕ\) := \[([^\]]*)\]$", source, re.M)
    check(len(tables) == 1, "four-cycle table")
    rows = tables[0].strip().splitlines()
    batch = obj["devices"]["67"]["records"]["4"]
    check(len(rows) == 20 and set(batch) == set(map(str, range(20))), "four-cycle count")
    for i, row in enumerate(rows):
        triple = re.fullmatch(r"\s*\((\d+),\s*(\d+),\s*(\d+)\)" + ("," if i < 19 else ""), row)
        check(triple is not None, f"four-cycle format at instance {i}")
        numbers = [Fraction(int(s), 10**16) for s in triple.groups()]
        check(numbers == [p[1] for p in batch[str(i)]], f"four-cycle scores at instance {i}")


def verified():
    raw = REFERENCE.read_bytes()
    check(sha256(raw).hexdigest() == SHA, "modified patch records")
    obj = json.loads(raw, parse_float=Fraction)
    count = check_hardware(obj, (TABLES / "ReviewIterateHardware.lean").read_text(),
                           (TABLES / "EmpiricalWeakRoundingData.lean").read_text())
    check_four_cycles(obj, (TABLES / "NewHardwareScores.lean").read_text())
    print(f"{count} patch records, 25 hardware scores, 100 directed endpoints and d=4 passed.")


if __name__ == "__main__":
    verified()
