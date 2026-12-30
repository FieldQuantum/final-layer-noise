"""Unsliced binary contraction trees with exact subtree reuse within each row.

Previous retained outcomes are fixed in each row's network. Current retained
sites end in variable trace/projector tensors. A scalar query changes just
one such leaf, so only its ancestors need recomputing. Evaluate both possible
outcomes and keep the chosen branch for the next site. No reuse across rows.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys

import cotengra as ctg
import numpy as np
import opt_einsum as oe

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import core


def _network(L, d, fixed, targets, rep, gates=None):
    """Light-cone-pruned double layer with open projectors on targets only."""
    layers = core.h0_h1_v1_v0_layers(L, d)
    _, active = core.backward_light_cone(layers, set(fixed) | set(targets))
    last = {q: t for t, group in enumerate(active) for j in group for q in layers[t][j]}
    sizes, leaves, wires, locations = {}, [], {}, {}
    values = []
    folded = rep == "folded_gate"
    trace = np.eye(2, dtype=np.complex128)
    if folded:
        trace = trace.reshape(4)

    def wire():
        i = len(sizes)
        sizes[i] = 4 if folded else 2
        return i

    def leaf(inds, arr):
        leaves.append(tuple(inds))
        if gates is not None:
            assert np.shape(arr) == tuple(sizes[i] for i in inds)
            values.append(arr)

    for t, group in enumerate(active):
        for j in group:
            pair = layers[t][j]
            incoming = [wires.get(q) for q in pair]
            outgoing = []
            for q in pair:
                if last[q] == t and q in fixed:
                    out = None
                elif folded:
                    out = (wire(),)
                    if last[q] == t and q not in targets:
                        leaf(out, trace)
                elif last[q] == t and q not in targets:
                    ix = wire()
                    out = (ix, ix)
                else:
                    out = (wire(), wire())
                outgoing.append(out)
                wires[q] = out
            legs = [v for v in outgoing+incoming if v is not None]
            tensor = None
            if gates is not None:
                slices = [fixed[q] if out is None else slice(None)
                          for q, out in zip(pair, outgoing)]
                slices += [0 if item is None else slice(None) for item in incoming]
                tensor = gates[t][j][tuple(slices)]
                if folded:
                    n = len(legs)
                    axes = [k for i in range(n) for k in (i, i+n)]
                    tensor = np.multiply.outer(tensor, tensor.conj()).transpose(axes).reshape((4,)*n)
            leaf([v[0] for v in legs], tensor)
            if not folded:
                leaf([v[1] for v in legs], tensor.conj() if gates is not None else None)
    for q in targets:
        locations[q] = len(leaves)
        leaf(wires[q], trace)
    return leaves, sizes, locations, values


def _trees(net, repeats, seed):
    inputs, sizes, _, _ = net
    for objective, mod, delta in (("flops", (.1, 1.2), 0), ("size", (.6, 2.5), 17)):
        rng = ctg.RandomGreedyOptimizer(max_repeats=repeats, costmod=mod,
                                        temperature=(1e-4, .12), seed=seed+delta,
                                        parallel=False)
        tr = rng.search(inputs, (), sizes)
        tr.subtree_reconfigure_(subtree_size=4, minimize=objective)
        yield tr, objective


def _tally(tr, locations, rep, objective):
    """Count binary operations for the actual cached execution schedule."""
    active = {tr.input_to_node(i): 0 for i in range(tr.N)}
    for n, i in enumerate(locations.values()):
        active[tr.input_to_node(i)] = 1 << n
    peak = max(map(tr.get_size, active))
    steps = cached = total = independent = 0
    for p, left, right in tr.traverse():
        # Each projector appears in exactly one leaf. For every projector
        # below p, evaluate p once per branch. If the first projector lies
        # elsewhere, p is also needed at the first query with all traces.
        mask = active[p] = active[left] | active[right]
        times = 2*mask.bit_count() + (1-(mask & 1))
        out = int(tr.get_size(p))
        flops = 8*int(tr.get_flops(p)) - 2*out
        peak = max(peak, out)
        # Drop stale ancestors before branching. At most two copies of
        # each affected intermediate coexist. Constant nodes need one.
        cached += out * (2 if mask else 1)
        steps += times
        total += times * flops
        independent += 2*len(locations)*flops
    assert active[tr.root] == (1 << len(locations))-1
    return dict(flops=total, peak_log2=math.log2(peak), representation=rep,
                retained=len(locations), steps=steps, cached_elements=cached,
                no_reuse_flops=independent, objective=objective)


def _plans(L, d, w, r, erased, repeats, seed, bits=None, gates=None):
    erased = frozenset(erased)
    targets = [q for q in range(r*L, (r+1)*L) if q not in erased]
    if not targets:
        return
    fixed = {q: 0 if bits is None else int(bits[q])
             for q in range(max(0, r-w)*L, r*L) if q not in erased}
    width = r - min(fixed)//L if fixed else 0
    for idx, rep in enumerate(("explicit_gate", "folded_gate")):
        net = _network(L, d, fixed, targets, rep, gates)
        s = core.path_seed_int(L, d, width, r*L, idx+30, seed)
        for tr, obj in _trees(net, repeats, s):
            yield _tally(tr, net[2], rep, obj), tr, net


def tree_cost(L, d, w, r, erased, repeats=6, seed=core.BASE_SEED):
    """Choose the lowest cached FLOPs across two layouts and two path searches."""
    if L < 2 or d < 4 or not (0 <= w < L and 0 <= r < L) or repeats < 1:
        raise ValueError("Invalid geometry or search budget")
    empty = dict(flops=0, peak_log2=0., representation="empty", retained=0,
                 steps=0, cached_elements=0, no_reuse_flops=0, objective="none")
    return min((plan for plan, _, _ in _plans(L, d, w, r, erased, repeats, seed)),
               key=lambda x: (x["flops"], x["cached_elements"]), default=empty)


def _replay(plan, tr, net, bits):
    """Execute both branches using the selected tree and the exact cache policy."""
    inputs, sizes, locations, arrays = net
    saved = {tr.input_to_node(i): a for i, a in enumerate(arrays)}
    legs = {tr.input_to_node(i): ix for i, ix in enumerate(inputs)}
    ops = list(tr.traverse())
    flops = steps = 0
    for p, _, _ in ops:
        legs[p] = tuple(tr.get_legs(p))
    assert core.exact_real_flops_from_tree(tr)["real_flops"] * 2*len(locations) == plan["no_reuse_flops"]
    for q, i in locations.items():
        changed = tr.input_to_node(i)
        branches = [{}, {}]
        for b in (0, 1):
            projector = np.zeros_like(arrays[i])
            projector.flat[3*b] = 1
            branches[b][changed] = projector
        for p, l, h in ops:
            moving = l in branches[0] or h in branches[0]
            if moving:
                saved.pop(p, None)
            elif p in saved:
                continue
            for branch in (branches if moving else [saved]):
                u = branch[l] if l in branch else saved[l]
                v = branch[h] if h in branch else saved[h]
                branch[p] = oe.contract(u, legs[l], v, legs[h], legs[p])
                k = math.prod(sizes[j] for j in set(legs[l]) & set(legs[h]))
                flops += branch[p].size * (8*k - 2)
                steps += 1
        yield q, np.array([b[tr.root] for b in branches])
        saved.update(branches[bits[q]])
        del branches
    assert steps == plan["steps"] and flops == plan["flops"]


def self_test():
    rng = np.random.default_rng(832871)
    count = runs = empty = 0
    joint = cond = 0.
    for L in (3, 4):
        layers, gates = core.draw_circuit_gates(L, 4, 81)
        born = core.evolve_statevector_numpy(L, layers, gates)
        bits = rng.integers(2, size=L*L)
        for mask in ((), tuple(np.flatnonzero(rng.random(L*L) < .38)), tuple(range(L))):
            for w in (0, L-1):
                for r in range(L):
                    if all(q in mask for q in range(r*L, (r+1)*L)):
                        assert tree_cost(L, 4, w, r, mask)["flops"] == 0
                        empty += 1
                        continue
                    for plan, tr, net in _plans(L, 4, w, r, mask, 3, 1759, bits, gates):
                        runs += 1
                        for q, result in _replay(plan, tr, net, bits):
                            idx = [slice(None)]*(L*L)
                            for j in range(max(0, r-w)*L, q):
                                if j not in mask:
                                    idx[j] = int(bits[j])
                            ref = np.empty(2)
                            for b in (0, 1):
                                idx[q] = b
                                ref[b] = born[tuple(idx)].sum()
                            np.testing.assert_allclose(result, ref, rtol=1e-10, atol=1e-13)
                            joint = max(joint, float(np.max(np.abs(result-ref))))
                            cond = max(cond, float(np.max(np.abs(result/result.sum()-ref/ref.sum()))))
                            count += 1
    assert count and cond < 1e-11
    return dict(plans=runs, queries=count, empty_rows=empty, max_joint_error=joint,
                max_conditional_error=cond, exact_operation_count=True)


if __name__ == "__main__":
    print(json.dumps(self_test(), allow_nan=False))
