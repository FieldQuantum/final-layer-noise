"""Validate cached symbolic counts by direct CPU replay, including forced slices."""
from __future__ import annotations

import json
import numpy as np

import engine
import replay


def reference(n, layers, gates, fixed, targets, bits):
    psi = np.zeros((2,)*n, dtype=np.complex128)
    psi.flat[0] = 1
    for row, group in zip(layers, gates):
        for pair, gate in zip(row, group):
            v = np.tensordot(gate, psi, axes=((2,3), tuple(pair)))
            psi = np.moveaxis(v, (0,1), tuple(pair))
    prob = abs(psi)**2
    cond = [slice(None)] * n
    for q in fixed:
        cond[q] = bits[q]
    answers = []
    for q in targets:
        branch = []
        for b in (0,1):
            cond[q] = b
            branch.append(prob[tuple(cond)].sum())
        answers.append(branch)
        cond[q] = bits[q]
    return np.array(answers)


def check():
    rng = np.random.default_rng(20261230)
    def haar():
        x = rng.normal(size=(4,4)) + 1j*rng.normal(size=(4,4))
        return np.linalg.qr(x)[0].reshape((2,)*4)
    errors = []
    for n, layers, fixed, targets in [
        (2, [[[1,0]]], [], [0,1]),
        (5, [[[2,1],[4,3]],[],[[0,2],[3,1]],[[4,1]],[[3,0],[2,4]]], [4], [2,1]),
        (6, [[[0,2],[3,1]],[[2,5],[0,1]],[[2,3]],[[4,5],[0,1]]]*2, [2,0], [4,1,5]),
        (6, [[[0,1],[2,3],[4,5]],[[0,1]]], [2,3], [1,0]),
    ]:
        gates = [[haar() for _ in row] for row in layers]
        bits = rng.integers(2, size=n).tolist()
        ref = reference(n, layers, gates, fixed, targets, bits)
        cone = engine._cone(layers, fixed, targets)
        for rep in engine.REPS:
            net = engine._network(cone, fixed, targets, rep, describe=True)
            arrays = replay._arrays(layers, gates, net[3], bits, rep)
            for obj, mod, delta in engine.OBJECTIVES:
                tr = engine._tree(net, 2, 991+delta, obj, mod)
                for sliced in (False, True):
                    if sliced:
                        i = net[0][net[2][0]][0]
                        tr.remove_ind_(i)
                        if len(net[1]) > 4:
                            tr.remove_ind_(next(j for j in reversed(net[1]) if j!=i))
                    stats = engine._tally(tr, net[2])
                    assert stats["flops"] <= stats["stream_flops"] <= stats["no_reuse_flops"]
                    fn = replay._compile(tr, net, arrays, targets, bits, "cpu")
                    val, f = fn()
                    np.testing.assert_allclose(val.numpy(), ref, rtol=2e-12, atol=2e-14)
                    errors.append(float(np.max(np.abs(val.numpy()-ref))))
                    assert f == stats["flops"]
        cost = engine.row_cost(layers, fixed, targets, 107, 2)
        assert cost == engine.row_cost(layers, fixed, targets, 107, 2)
        assert cost["plain"]["flops"] == cost["sliced"]["flops"]
        assert engine.row_cost(layers, fixed, [], 107)["plain"]["flops"] == 0
        json.dumps(cost, allow_nan=False)
        fn = replay.prepare(layers,gates,fixed,targets,bits,cost["plain"],2,"cpu")
        for _ in range(2):
            val,f = fn()
            np.testing.assert_allclose(val.numpy(), ref, rtol=2e-12, atol=2e-14)
            assert f == cost["plain"]["flops"]
    return dict(replays=len(errors), max_abs_error=max(errors), exact_flop_checks=True)


if __name__ == "__main__":
    print(json.dumps(check()))
