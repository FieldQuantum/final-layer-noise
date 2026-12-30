"""Per-row arithmetic on layered two-qubit gate lists.

The input is a list of matchings. Absorb one-site unitaries and the final
rotations into incident two-site gates before this count. Only the shapes of
these effective gates matter. Initial states and fixed measurement bits are
boundary slices. Gates outside the backward cone cancel by unitarity.

A trace leaf on each target changes to each possible projector in turn.
Only ancestors of that leaf are updated. Results for the sampled branch
remain in cache for the next target. No inter-row/subsequent-sample reuse.
A sliced scalar query reduces all slices before choosing the branch. The
primary sliced count retains a cache per slice, and its cached_elements
includes all copies. The per-tensor cap alone does not guarantee feasibility.
stream_flops allows the caches to be discarded after each target and slice.
All counts are Python integers, including the sum of costs over slices.
"""
from __future__ import annotations

import hashlib
import math

import cotengra as ctg

MAX_ELEMS = 1 << 26
REPS = ("explicit_gate", "folded_gate")
OBJECTIVES = (("flops", (.1, 1.2), 0), ("size", (.6, 2.5), 17))


def _cone(layers, fixed, targets):
    live = set(fixed) | set(targets)
    last, keep = {}, []
    for t in reversed(range(len(layers))):
        occupied = set()
        group = []
        for j, pair in enumerate(layers[t]):
            a, b = pair
            if a == b or a in occupied or b in occupied:
                raise ValueError(f"overlapping two-site gates in layer {t}")
            occupied.update(pair)
            if a in live or b in live:
                live.update(pair)
                group.append((t, j, pair))
                last.setdefault(a, t)
                last.setdefault(b, t)
        keep.append(group)
    if live.difference(last):
        raise ValueError("isolated measured qubit, missing gate data")
    return [x for group in reversed(keep) for x in group], last


def _network(cone, fixed, targets, rep, describe=False):
    """Build ordinary, non-hyperedge TN with optional numeric replay metadata."""
    active, last = cone
    folded = rep == "folded_gate"
    sizes, inputs, projectors, wires, specs = {}, [], [], {}, []

    def wire():
        i = len(sizes)
        sizes[i] = 4 if folded else 2
        return i

    def leaf(legs, spec):
        inputs.append(tuple(legs))
        if describe:
            specs.append(spec)

    for t, j, pair in active:
        incoming = [wires.get(q) for q in pair]
        outgoing = []
        for q in pair:
            if t == last[q] and q in fixed:
                out = None
            elif folded:
                out = (wire(),)
                if t == last[q] and q not in targets:
                    leaf(out, ("trace", q))
            elif t == last[q] and q not in targets:
                i = wire()
                out = (i, i)
            else:
                out = (wire(), wire())
            outgoing.append(out)
            wires[q] = out
        axes = outgoing + incoming
        legs = [v for v in axes if v is not None]
        spec = (t, j, tuple(v is None for v in axes)) if describe else None
        leaf((v[0] for v in legs), ("ket", spec))
        if not folded:
            leaf((v[1] for v in legs), ("bra", spec))
    for q in targets:
        projectors.append(len(inputs))
        leaf(wires[q], ("trace", q))
    return inputs, sizes, projectors, specs


def _tree(net, repeats, seed, objective, mod):
    rg = ctg.RandomGreedyOptimizer(
        max_repeats=repeats, costmod=mod, temperature=(1e-4, .12),
        parallel=False, accel=False, seed=seed)
    tr = rg.search(net[0], (), net[1])
    tr.subtree_reconfigure_(subtree_size=4, minimize=objective, seed=seed)
    return tr


def _tally(tr, projectors):
    """Replay the support changes of every cached intermediate for one row."""
    cut = set(tr.sliced_inds)
    dims = tr.size_dict
    ns = math.prod(int(dims[i]) for i in cut)
    m = len(projectors)
    nodes = [tr.input_to_node(i) for i in range(tr.N)]
    active = dict.fromkeys(nodes, 0)
    legs = {n: set(ix) - cut for n, ix in zip(nodes, tr.inputs)}
    for j, pos in enumerate(projectors):
        active[nodes[pos]] = 1 << j
    # Each unsliced index occurs exactly twice. No unary trace or diagonal.
    # Reconstruct each contraction directly from its child legs, so removed
    # indices never contribute to K or M even for an entirely scalar product.
    def size(ix):
        return math.prod(int(dims[a]) for a in ix)

    peak = max(map(size, legs.values()))
    total = independent = stream = cached = steps = 0
    for p, l, r in tr.traverse():
        x, y = legs.pop(l), legs.pop(r)
        out = legs[p] = x ^ y
        M, K = size(out), size(x & y)
        flop = M * (8*K - 2)
        peak = max(peak, M)
        mask = active[p] = active[l] | active[r]
        hits = mask.bit_count()
        # If the first queried target lies outside p, p is also computed
        # once with all its targets traced, before the first branch update.
        times = 2 * hits + (1 - (mask & 1))
        total += times * flop
        independent += 2 * m * flop
        stream += (m + hits) * flop
        steps += times
        cached += M * (2 if mask else 1)
    if legs != {tr.root: set()} or active[tr.root] != (1 << m) - 1:
        raise ArithmeticError("incomplete scalar contraction")
    reductions = 2 * m * 2 * (ns - 1)
    return dict(flops=ns*total + reductions, peak_log2=math.log2(peak),
                peak_elements=peak, slices=ns, sliced_inds=sorted(map(int, cut)),
                reduction_flops=reductions, steps=ns*steps,
                cached_elements=ns*cached, per_slice_cache_elements=cached,
                stream_flops=ns*stream + reductions,
                no_reuse_flops=ns*independent + reductions)


def _candidates(cone, fixed, targets, seed, repeats, cap):
    for idx, rep in enumerate(REPS):
        net = _network(cone, fixed, targets, rep)
        for obj, mod, delta in OBJECTIVES:
            s = (seed + 1009*idx + delta) % (1 << 32)
            tr = _tree(net, repeats, s, obj, mod)
            path_sha = hashlib.sha256(repr(tr.get_ssa_path()).encode()).hexdigest()
            meta = dict(representation=rep, objective=obj, path_seed=s,
                        slice_seed=s+31, path_sha256=path_sha, tensors=tr.N)
            plain = dict(**_tally(tr, net[2]), **meta)
            if plain["peak_elements"] > cap:
                tr.slice_(target_size=cap, max_repeats=1, seed=s+31)
                sliced = dict(**_tally(tr, net[2]), **meta)
                if sliced["peak_elements"] > cap:
                    raise ArithmeticError("sliced plan exceeds per-tensor cap")
            else:
                sliced = plain.copy()
            yield plain, sliced
            del tr


def row_cost(layers, fixed, targets, seed, repeats=24):
    """Return independently selected best plain and 2^26-sliced row plans."""
    fixed, targets, seed, repeats = tuple(fixed), tuple(targets), int(seed), int(repeats)
    if len(set(fixed + targets)) != len(fixed) + len(targets) or repeats < 1:
        raise ValueError("sites must be distinct and repeats must be positive")
    header = dict(seed=seed, repeats=repeats, retained=len(targets))
    if not targets:
        empty = dict(flops=0, peak_log2=0., peak_elements=0, slices=1,
                     sliced_inds=[], steps=0, reduction_flops=0, cached_elements=0,
                     per_slice_cache_elements=0, stream_flops=0, no_reuse_flops=0,
                     representation="empty", objective="none", tensors=0,
                     path_seed=None, slice_seed=None, path_sha256=None)
        return dict(**header, gates=0, plain=empty, sliced=empty.copy())
    cone = _cone(layers, fixed, targets)
    plans = list(_candidates(cone, frozenset(fixed), targets, seed, repeats, MAX_ELEMS))
    def best(k):
        return min((p[k] for p in plans), key=lambda x: (x["flops"], x["cached_elements"]))
    return dict(**header, gates=len(cone[0]), plain=best(0), sliced=best(1))
