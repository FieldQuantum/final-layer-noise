"""Execute the masked reuse plans and check them against exact Born tables."""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import sys

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
import opt_einsum as oe

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core import draw_circuit_gates, evolve_statevector_numpy, exact_log_P_and_Q_from_prob_table
from rowplan import row_plan


def _row(L, d, w, r, erased, rep, gates, bits, born, stats):
    plan = row_plan(L, d, w, r, erased, rep, gates=gates, bits=bits)
    first = L * r
    cols = tuple(c for c in range(L) if first + c not in erased)
    if tuple(plan["retained"]) != cols:
        raise AssertionError("Incorrect retained columns")
    queries = tuple(c for op, c, _, _ in plan["steps"] if op == "M")
    if queries != cols or (not cols and plan["steps"]):
        raise AssertionError("Unexpected marginal schedule")
    if not cols:
        stats["empty_rows"] += 1
        return 0.0
    info = plan["info"]
    right, left = {}, None
    logq = 0.0
    for op, c, inputs, output in plan["steps"]:
        site = first + c
        if op not in ("R", "L", "M"):
            raise ValueError(op)
        tracing = op == "R" or site in erased

        def execute(bit):
            # Contract the actual index lists consumed by the cost planner.
            arrays = []
            if op != "R" and c:
                arrays.append(left)
            if op == "R" and c+1 < L:
                arrays.append(right[c+1])
            arrays.extend(info["base_buckets_arr"][c])
            arrays.extend(info["traced_extra_arr"][c] if tracing
                          else info["make_fixed_extra_arr"](c, bit))
            if op == "M" and c+1 < L:
                arrays.append(right[c+1])
            expr = []
            for a, ix in zip(arrays, inputs, strict=True):
                if np.shape(a) != tuple(info["size_dict"][j] for j in ix):
                    raise AssertionError("Incorrect input tensor shape")
                expr.extend([a, ix])
            return oe.contract(*expr, output, optimize="greedy")

        if op == "R":
            right[c] = execute(None)
        elif op == "L":
            left = execute(int(bits[site]))
        else:
            # Compute an independent reference for both outcomes by summing
            # over ALL remaining qubits, including losses inside this row.
            idx = [slice(None)] * (L * L)
            for q in range(max(0, r-w) * L, site):
                if q not in erased:
                    idx[q] = int(bits[q])
            ref = np.empty(2)
            vals = np.empty(2, dtype=np.complex128)
            for b in (0, 1):
                idx[site] = b
                ref[b] = born[tuple(idx)].sum()
                vals[b] = info["scalar_prefactor"] * execute(b)
            cond = vals.real / vals.real.sum()
            e1 = float(np.max(np.abs(vals-ref)))
            e2 = float(np.max(np.abs(cond-ref/ref.sum())))
            if not (e1 < 1e-11 and e2 < 1e-11):
                raise AssertionError((L, d, w, r, c, erased, rep, vals, ref))
            stats["max_joint_error"] = max(e1, stats["max_joint_error"])
            stats["max_conditional_error"] = max(e2, stats["max_conditional_error"])
            stats["retained_queries"] += 1
            logq += math.log(cond[bits[site]])
    return logq


def check():
    stats = dict(grids=[3,4], depth=4, seed=20261230, empty_rows=0, retained_queries=0,
                 logq_checks=0, max_joint_error=0., max_conditional_error=0., max_logq_error=0.)
    rng = np.random.default_rng(stats["seed"])
    for L in stats["grids"]:
        d, n = stats["depth"], L*L
        layers, gates = draw_circuit_gates(L, d, 17+L)
        born = evolve_statevector_numpy(L, layers, gates)
        # Include the two extremes, random losses, and isolated retained
        # targets with leading, interior and trailing traced-out positions.
        masks = [np.ones(n, bool), np.zeros(n, bool), rng.random(n) >= .2,
                 rng.random(n) >= .5, np.arange(n) % L == 1,
                 np.isin(np.arange(n), [0, L-1, 2*L+1, n-1])]
        for keep in masks:
            erased = tuple(map(int, np.flatnonzero(~keep)))
            bits = rng.integers(0, 2, n)
            logp, logq = exact_log_P_and_Q_from_prob_table(born, L, bits, keep, range(L))
            for rep in ("explicit_gate", "folded_gate"):
                for w in range(L):
                    actual = sum(_row(L,d,w,r,erased,rep,gates,bits,born,stats) for r in range(L))
                    err = abs(actual - logq[w])
                    if w == L-1:
                        err = max(err, abs(actual-logp))
                    if not err < 1e-10:
                        raise AssertionError((L, w, erased, rep, actual, logq[w]))
                    stats["max_logq_error"] = max(err, stats["max_logq_error"])
                    stats["logq_checks"] += 1
    return stats


if __name__ == "__main__":
    print(json.dumps(check(), allow_nan=False))
