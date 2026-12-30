"""Small exhaustive tests. Requires PyTorch only for the independent replays."""
import json
import math
from pathlib import Path
import sys

import cotengra as ctg
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import engine
import replay
from test_engine import reference
from reliable.analytic import compile_terms, direct_cost, mean_cost


def check():
    rng = np.random.default_rng(2736571)

    def haar():
        z = rng.normal(size=(4,4)) + 1j*rng.normal(size=(4,4))
        return np.linalg.qr(z)[0].reshape((2,)*4)

    samples = [
        (2, [[[1,0]]], [], [0,1]),
        (5, [[[2,1],[4,3]],[],[[0,2],[3,1]],[[4,1]],[[3,0],[2,4]]], [4], [2,1]),
        (6, [[[0,2],[3,1]],[[2,5],[0,1]],[[2,3]],[[4,5],[0,1]]]*2, [2,0], [4,1,5]),
        # Last gate with two fixed outputs, disconnected scalar components.
        (6, [[[0,1],[2,3],[4,5]],[[0,1]]], [3,2], [1,0]),
        (7, [[[1,6],[3,4]],[[4,0],[1,2],[3,5]],[[0,6],[3,1],[4,5]]], [1,0,4], [6,2,3]),
    ]
    errors, mean_errors = [], []
    count = 0
    for n, layers, fixed, targets in samples:
        gates = [[haar() for _ in row] for row in layers]
        bits = rng.integers(2,size=n).tolist()
        t, h = len(targets), len(fixed)
        cone = engine._cone(layers, fixed, targets)
        net = engine._network(cone, fixed, targets, 'explicit_gate')
        for obj, mod, delta in engine.OBJECTIVES:
            tr = engine._tree(net, 2, 997+delta, obj, mod)
            ssa = tr.get_ssa_path()
            terms = compile_terms(layers, fixed, targets, ssa)
            assert mean_cost(terms, t, 0) == engine._tally(tr,net[2])['flops']
            sums = [0]*(h+t+1)
            for e in range(1<<h):
                # Build every extra trace wire directly and preserve the full cone.
                keep = [q for j,q in enumerate(fixed) if not (e>>j & 1)]
                edges, sizes, pos, spec = engine._network(cone, keep, targets, 'explicit_gate', describe=True)
                assert len(sizes) == len(net[1]) + e.bit_count()
                tree = ctg.ContractionTree.from_path(edges, (), sizes, ssa_path=ssa, check=True)
                arrays = replay._arrays(layers, gates, spec, bits, 'explicit_gate')
                for m in range(1<<t):
                    retained = [q for j,q in enumerate(targets) if not (m>>j & 1)]
                    active = [p for j,p in enumerate(pos) if not (m>>j & 1)]
                    f = direct_cost(terms, t, e, m)
                    sums[m.bit_count()+e.bit_count()] += f
                    count += 1
                    if not retained:
                        assert f == 0
                        continue
                    assert f == engine._tally(tree, active)['flops']
                    # Retain all trace tensors, update just the selected projectors.
                    masked = (edges, sizes, active, spec)
                    val, measured = replay._compile(tree, masked, arrays, retained, bits, 'cpu')()
                    assert f == measured
                    ref = reference(n, layers, gates, keep, retained, bits)
                    np.testing.assert_allclose(val.numpy(), ref, rtol=2e-12, atol=2e-14)
                    errors.append(float(np.max(abs(val.numpy()-ref))))
            for g in (0., .0002, .002, .02, .1, .2, .5, .9, .999999999, 1.):
                exact = math.fsum(total * g**k * (1-g)**(h+t-k) for k,total in enumerate(sums))
                measured = mean_cost(terms,t,g)
                assert math.isclose(exact,measured,rel_tol=2e-14)
                mean_errors.append(abs(exact-measured)/max(1e-300,exact))
    return dict(exhaustive_masks=count, numeric_replays=len(errors), max_abs_error=max(errors),
                mean_checks=len(mean_errors), max_mean_relative_error=max(mean_errors))


if __name__ == '__main__':
    print(json.dumps(check()))
