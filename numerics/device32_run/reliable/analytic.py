"""Unsliced, mask-independent SSA paths with exact Bernoulli mask averaging.

The original cone and all target leaves stay present. A missing history
measurement connects its gate's ket and bra by a new 2-dimensional wire.
A missing target stays traced. This evaluates a specific legal route, not
the expectation of an optimizer that may pick a new tree on each mask.
"""
from __future__ import annotations
import math

try:
    import engine
except ModuleNotFoundError as e:
    if e.name != "engine":
        raise
    from .. import engine


def compile_terms(layers, fixed, targets, ssa):
    """Emit (output dim, summed dim, target bits, crossing history, joined history).

    Both bit orderings follow the argument lists, low bit first. The SSA path
    must be binary, on engine._network(..., 'explicit_gate') input indices.
    """
    fixed, targets = tuple(fixed), tuple(targets)
    if len(set(fixed + targets)) != len(fixed + targets):
        raise ValueError("duplicate history/target site")
    cone = engine._cone(layers, fixed, targets)
    inputs, sizes, projectors, desc = engine._network(
        cone, frozenset(fixed), targets, 'explicit_gate', describe=True)
    if any(d != 2 for d in sizes.values()):
        raise ValueError("only binary wires are supported")
    history = {q: 1 << i for i, q in enumerate(fixed)}
    target = {pos: 1 << j for j, pos in enumerate(projectors)}
    nodes = {}
    for i, (legs, (kind, spec)) in enumerate(zip(inputs, desc)):
        extra = 0
        if kind != 'trace':
            t, j, cut = spec
            for q, sliced in zip(layers[t][j], cut[:2]):
                if sliced:
                    extra |= history[q]
        nodes[i] = (sum(1 << x for x in legs), target.get(i, 0), extra)
    terms = []
    for i, (l, r) in enumerate(ssa, start=len(inputs)):
        a, p, u = nodes.pop(l)
        b, q, v = nodes.pop(r)
        legs, mask, across = nodes[i] = (a ^ b, p | q, u ^ v)
        terms.append((1 << legs.bit_count(), 1 << (a & b).bit_count(),
                      mask, across, u & v))
    if len(nodes) != 1 or next(iter(nodes.values())) != (0, (1 << len(targets))-1, 0):
        raise ValueError("incomplete scalar contraction")
    return terms


def direct_cost(terms, t, hist_erased, target_erased):
    """Exact integer FLOPs for one pair of local replacement masks."""
    if min(t, hist_erased, target_erased) < 0 or target_erased >> t:
        raise ValueError("invalid bit mask or target count")
    kept = ((1 << t) - 1) ^ int(target_erased)
    if not kept:
        return 0
    first = kept & -kept
    total = 0
    for M, K, mask, across, inner in terms:
        times = 2 * (mask & kept).bit_count() + int(not (mask & first))
        out_size = M << (across & hist_erased).bit_count()
        summed_size = K << (inner & hist_erased).bit_count()
        total += times * out_size * (8 * summed_size - 2)
    return total


def mean_cost(terms, t, gamma):
    """Exact finite expectation (to float precision), without mask sampling.

    Each retained descendant triggers two updates. A cold-cache evaluation
    occurs iff the first retained target is outside this subtree. The chance
    it is j is (1-gamma)*gamma**j. No retained target means no work.
    History bits independently double the applicable dimensions on erasure.
    """
    if t < 0 or not 0 <= gamma <= 1:
        raise ValueError("invalid target count or replacement probability")
    if not t or gamma == 1:
        return 0
    if gamma == 0:
        return direct_cost(terms, t, 0, 0)
    g = float(gamma)
    times = {}
    powers = {0: 1.0}
    first = [g**j for j in range(t)]
    costs = []
    for M, K, mask, across, inner in terms:
        if mask not in times:
            cold = math.fsum(v for j, v in enumerate(first) if not (mask >> j & 1))
            times[mask] = (1-g) * (2*mask.bit_count() + cold)
        a, b = across.bit_count(), inner.bit_count()
        if a not in powers:
            powers[a] = (1+g)**a
        if b not in powers:
            powers[b] = (1+g)**b
        costs.append(times[mask] * M * powers[a] * (8*K*powers[b]-2))
    return math.fsum(costs)
