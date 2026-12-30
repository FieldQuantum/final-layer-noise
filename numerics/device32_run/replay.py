"""Numeric replay of an engine.row_cost plan, for small-grid validation only.

Supply gates[t][j] as effective unitaries with any single-qubit rotations
absorbed. Pair (a,b) uses axes (out_a,out_b,in_a,in_b). bits is a complete
binary test string. Pairs of branch weights are unnormalized. Choosing the
specified branch instead of drawing random outcomes makes timings repeatable.
"""
from __future__ import annotations

import hashlib
import itertools
import math
import numpy as np
import torch

import engine


def _arrays(layers, gates, specs, bits, rep):
    folded = rep == "folded_gate"
    trace = np.eye(2, dtype=np.complex128)
    arrays = []
    for kind, spec in specs:
        if kind == "trace":
            arrays.append(trace.reshape(4) if folded else trace)
            continue
        t, j, fixed = spec
        a, b = layers[t][j]
        idx = tuple(i if f else slice(None) for i, f in zip((bits[a], bits[b], 0, 0), fixed))
        tensor = np.asarray(np.asarray(gates[t][j],dtype=np.complex128).reshape((2,)*4)[idx])
        if folded:
            d = tensor.ndim
            order = [k for i in range(d) for k in (i, i+d)]
            tensor = np.multiply.outer(tensor, tensor.conj()).transpose(order).reshape((4,)*d)
        elif kind == "bra":
            tensor = tensor.conj()
        arrays.append(tensor)
    return arrays


def _compile(tr, net, arrays, targets, bits, device):
    """Materialize leaves and prepare pairwise axes only, never cache intermediates here."""
    ix, dims, pos, _ = net
    ids = [tr.input_to_node(i) for i in range(tr.N)]
    cut = tuple(sorted(tr.sliced_inds))
    axes = {p: tuple(i for i in row if i not in cut) for p, row in zip(ids, ix)}
    ops = []
    for p, l, r in tr.traverse():
        shared = sorted(set(axes[l]) & set(axes[r]))
        contracted = ([axes[l].index(i) for i in shared], [axes[r].index(i) for i in shared])
        axes[p] = tuple(i for i in axes[l]+axes[r] if i not in shared)
        K = math.prod(dims[i] for i in shared)
        ops.append((p, l, r, contracted, 8*K-2))
    data = [torch.as_tensor(x, dtype=torch.complex128, device=device) for x in arrays]
    initial = []
    for values in itertools.product(*(range(dims[i]) for i in cut)):
        fixed = dict(zip(cut, values))
        idx = [tuple(fixed.get(i, slice(None)) for i in row) for row in ix]
        leaves = {p: x[s] for p, x, s in zip(ids, data, idx)}
        choices = []
        for k in pos:
            pair = []
            for b in (0, 1):
                proj = np.zeros_like(arrays[k])
                proj.flat[3*b] = 1
                pair.append(torch.as_tensor(proj, device=device)[idx[k]])
            choices.append(pair)
        initial.append((leaves, choices))

    @torch.inference_mode()
    def run():
        # Keep distinct caches for each slice. The chosen branch is shared
        # across slices only after the two branch weights have been reduced.
        saved = [leaves.copy() for leaves, _ in initial]
        flops = 0
        answers = []
        for j, (q, k) in enumerate(zip(targets, pos)):
            result = None
            for (leaves, choices), cache in zip(initial, saved):
                pair = choices[j]
                branches = [{ids[k]: x} for x in pair]
                for p, l, r, contracted, rate in ops:
                    changing = l in branches[0] or r in branches[0]
                    if changing:
                        cache.pop(p, None)
                    elif p in cache:
                        continue
                    for local in (branches if changing else [cache]):
                        x = local[l] if l in local else cache[l]
                        y = local[r] if r in local else cache[r]
                        local[p] = torch.tensordot(x, y, dims=contracted)
                        flops += local[p].numel() * rate
                part = torch.stack([branch[tr.root] for branch in branches])
                if result is None:
                    result = part
                else:
                    result += part
                    flops += 4
                cache.update(branches[bits[q]])
                del local, x, y, branches
            answers.append(result)
        return torch.stack(answers), flops
    return run


def prepare(layers, gates, fixed, targets, bits, plan, repeats=24,
            device="cuda:0", max_slices=256):
    """Rebuild and verify a chosen path, returning a callable for warmup/timing.

    The caller is responsible for checking available memory, resetting peak
    stats and synchronizing CUDA before/after timed calls. max_slices bounds
    actual replay work without changing the theoretical arithmetic counts.
    """
    if not len(targets):
        return lambda: (torch.empty((0,2), dtype=torch.complex128, device=device), 0)
    if plan["slices"] > max_slices:
        raise ValueError("too many slices for numeric replay")
    bits = tuple(map(int,bits))
    if any(i not in (0,1) for i in bits):
        raise ValueError("bits must be binary")
    cone = engine._cone(layers, fixed, targets)
    rep = plan["representation"]
    net = engine._network(cone, fixed, targets, rep, describe=True)
    obj = plan["objective"]
    mod = next(mod for name, mod, _ in engine.OBJECTIVES if name == obj)
    tr = engine._tree(net, repeats, plan["path_seed"], obj, mod)
    if hashlib.sha256(repr(tr.get_ssa_path()).encode()).hexdigest() != plan["path_sha256"]:
        raise ValueError("reconstructed path differs from the published search")
    for ix in plan["sliced_inds"]:
        tr.remove_ind_(ix)
    tally = engine._tally(tr, net[2])
    if any(plan[k] != v for k,v in tally.items()):
        raise ValueError("reconstructed arithmetic differs from search")
    arrays = _arrays(layers, gates, net[3], bits, rep)
    return _compile(tr, net, arrays, targets, bits, device)
