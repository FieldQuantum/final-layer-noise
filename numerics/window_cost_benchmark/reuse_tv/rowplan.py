"""Actual left/right column contractions for one masked Haar sampling row.

Use the same full-row layout, both closings (explicit and folded) and unsliced
search policy for the window, masked full and clean full samplers.  A replaced
site carries a trace in every environment.  All FLOPs count complex arithmetic
as real operations per sample.  Peak is the largest *single* tensor in elements
on a log2 scale.  No assumption about feasibility on a given GPU is made.
"""
from __future__ import annotations

from functools import lru_cache
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from advantage_study.run_dir2_unsliced_and_reuse import (
    _optimize_tree_unsliced,
    build_row_column_buckets,
)
from core import BASE_SEED


def row_plan(L, d, w, r, erased, representation, gates=None, bits=None):
    """Return executable einsum signatures in contraction order.

    R goes right to left, tracing future outputs.  M is evaluated for each
    of the two outcomes.  L advances once using the sampled or traced closure.
    The same signatures can be executed directly against the arrays in info.
    """
    if L < 2 or not (0 <= w < L and 0 <= r < L) or d < 1:
        raise ValueError("Invalid lattice, depth, row or window")
    erased = frozenset(erased)
    if any(q < 0 or q >= L*L for q in erased):
        raise ValueError("Erased site outside lattice")
    fixed_prev = {q: (0 if bits is None else int(bits[q]))
                  for q in range(max(0, r-w)*L, r*L) if q not in erased}
    retained = tuple(c for c in range(L) if r*L+c not in erased)
    info = build_row_column_buckets(L, d, r, fixed_prev, gates, representation)
    base = info["base_buckets_ix"]
    traced = [base[c]+info["traced_extra_ix"][c] for c in range(L)]
    fixed = [base[c]+info["fixed_extra_ix"][c] for c in range(L)]
    # Each closing touches exactly the same output wires in a column.
    # Only their values and the grouping into tensors differ.
    live = set()
    cuts = []
    for col in traced:
        for legs in col:
            live.symmetric_difference_update(legs)
        cuts.append(tuple(sorted(live)))
    if cuts.pop():
        raise ValueError("Open output wires at end of row")

    steps = []
    if retained:
        # At c a right tensor is needed only for M, not to propagate L.
        for c in range(L-1, retained[0], -1):
            suffix = [cuts[c]] if c < L-1 else []
            steps.append(("R", c, suffix+traced[c], cuts[c-1]))
        for c in range(retained[-1]+1):
            prefix = [cuts[c-1]] if c > 0 else []
            local = prefix + (fixed[c] if c in retained else traced[c])
            if c in retained:
                suffix = [cuts[c]] if c < L-1 else []
                steps.append(("M", c, local+suffix, ()))
            if c < retained[-1]:
                steps.append(("L", c, local, cuts[c]))
    return dict(info=info, fixed_prev=fixed_prev, retained=retained,
                cuts=cuts, steps=steps)


@lru_cache(maxsize=16384)
def _search(inputs, output, dims, repeats, seed):
    """Share path planning across identical local signatures, never arithmetic."""
    sd = dict(enumerate(dims))
    flops, peak = _optimize_tree_unsliced(inputs, output, sd, 0, seed, repeats)
    # cotengra contraction_width may omit input tensors.
    peak_elems = max(math.prod(dims[i] for i in legs) for legs in (*inputs, output))
    return int(flops), max(float(peak), math.log2(peak_elems))


def _cost(inputs, output, sizes, repeats, seed):
    # Rename edges in order of first appearance so identical subproblems use
    # identical seeds, labels and path choices across all masks and windows.
    names = {}
    canonical = tuple(tuple(names.setdefault(i, len(names)) for i in legs)
                      for legs in inputs)
    return _search(canonical, tuple(names[i] for i in output),
                   tuple(sizes[i] for i in names), repeats, seed)


def _evaluate(plan, rep, repeats, seed):
    info = plan["info"]
    sd = info["size_dict"]
    active = plan["retained"]
    by_op = dict(R=0, M=0, L=0)
    peak = 0.0
    for op, c, inputs, output in plan["steps"]:
        flops, pk = _cost(inputs, output, sd, repeats, seed)
        by_op[op] += flops * (2 if op == "M" else 1)
        peak = max(peak, pk)
    # Disconnected, constant factors are multiplied once per row, followed
    # by one multiplication into each scalar result (no inputs at all if
    # the row is empty). They arise only on degenerate small geometries.
    scalars = sum(info["n_scalar_by_col"])
    extra = 6 * (scalars-1 + 2*len(active)) if scalars and active else 0
    # Right environments outside the retained targets may be released as
    # the right sweep proceeds. Count only those saved for later M queries.
    cache = sum(math.prod(sd[j] for j in plan["cuts"][c])
                for c in active if c < len(plan["cuts"]))
    return dict(flops=sum(by_op.values())+extra, peak_log2=peak,
                representation=rep, retained=len(active),
                steps=len(plan["steps"])+len(active),
                right_flops=by_op["R"], left_flops=by_op["L"],
                marginal_flops=by_op["M"], scalar_flops=extra,
                cached_right_elements=cache)


def row_cost(L, d, w, r, erased, repeats=6, seed=BASE_SEED):
    """Minimize FLOPs over the two representations, breaking ties by peak."""
    if repeats < 1 or seed < 0:
        raise ValueError("Invalid search budget or seed")
    erased = frozenset(erased)
    candidates = [_evaluate(row_plan(L, d, w, r, erased, rep), rep, repeats, seed)
                  for rep in ("folded_gate", "explicit_gate")]
    return min(candidates, key=lambda v: (v["flops"], v["peak_log2"]))
