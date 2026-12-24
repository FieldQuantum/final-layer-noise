"""Finite-size check of the window sampler. Python >=3.10 and NumPy.
Run python3 verification.py from the directory containing main.tex.
No truncation of the state or sampling of masks or output strings is used.
"""
import csv
from itertools import product
from pathlib import Path

import numpy as np


def apply_axis(tensor, matrix, axis):
    """Multiply an axis by an output-by-input matrix."""
    return np.moveaxis(np.tensordot(matrix, tensor, axes=(1, axis)), 0, axis)


def ideal_probabilities(side, depth, rng):
    state = np.zeros((2,) * (side * side), dtype=complex)
    state.flat[0] = 1
    for layer in range(depth):
        stride = 1 if layer % 4 < 2 else side
        for site in range(side * side):
            coord = (site // stride) % side
            if coord % 2 != layer % 2 or coord + 1 >= side:
                continue
            z = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
            unitary, triangular = np.linalg.qr(z)
            diag = np.diag(triangular)
            unitary *= diag / np.abs(diag)
            pair = (site, site + stride)
            permuted = np.moveaxis(state, pair, (0, 1))
            amplitudes = unitary @ permuted.reshape(4, -1)
            state = np.moveaxis(amplitudes.reshape(state.shape), (0, 1), pair)
    prob = np.abs(state) ** 2
    assert abs(prob.sum() - 1) < 1e-12
    return prob


def row_kernels(prob, side, width):
    """Each history site has values 0, 1, or 2 (not recorded)."""
    sum_or_keep = np.array([[1., 0.], [0., 1.], [1., 1.]])
    rows = []
    for row in range(side):
        first = max(row - width, 0) * side
        past = row * side - first
        kernel = np.ones((3,) * past)
        for site in range(row * side, (row + 1) * side):
            drop = tuple(range(first)) + tuple(range(site + 1, prob.ndim))
            joint = prob.sum(axis=drop)
            for axis in range(site - first):
                joint = apply_axis(joint, sum_or_keep, axis)
            denom = joint.sum(axis=-1, keepdims=True)
            cond = np.divide(joint, denom, out=np.full_like(joint, 0.5), where=denom > 0)
            # If the target is missing, its conditional factor is one.
            factor = np.concatenate([cond, np.ones_like(denom)], axis=-1)
            kernel = kernel[..., None] * factor
        rows.append(kernel)
    return rows


def mixture(rows, side, width, rate, fill_zero):
    """Sum over all masks, converting each expired row to binary outputs."""
    out = np.array(1.)
    count = 0
    mapping = np.array([[1 - rate, 0., rate * fill_zero],
                        [0., 1 - rate, rate * (1 - fill_zero)]])
    for row, kernel in enumerate(rows):
        out = out.reshape(out.shape + (1,) * side) * kernel
        finished = (row + 1 - width) * side if row + 1 < side else side * side
        while count < finished:
            out = apply_axis(out, mapping, count)
            count += 1
    assert abs(out.sum() - 1) < 1e-11 and out.min() >= 0
    return out


def exact_output(prob, rate, fill_zero):
    transition = (1 - rate) * np.eye(2) + rate * np.array([[fill_zero], [1 - fill_zero]])
    for axis in range(prob.ndim):
        prob = apply_axis(prob, transition, axis)
    return prob


def direct_enumeration(prob, side, width, rate, fill_zero):
    """Independent small-instance reference, enumerating every partial string."""
    result = np.zeros_like(prob)
    for record in product(range(3), repeat=prob.ndim):
        weight = 1.
        output = np.array(1.)
        for site, value in enumerate(record):
            if value == 2:
                weight *= rate
                signal = np.array([fill_zero, 1 - fill_zero])
            else:
                first = max(0, site // side - width) * side
                index = [slice(None)] * prob.ndim
                for k in range(first, site):
                    if record[k] != 2:
                        index[k] = record[k]
                denom = prob[tuple(index)].sum()
                index[site] = value
                weight *= (1 - rate) * prob[tuple(index)].sum() / denom
                signal = np.eye(2)[value]
            output = np.multiply.outer(output, signal)
        result += weight * output
    return result


def check():
    rng = np.random.default_rng(712)
    p = ideal_probabilities(2, 8, rng)
    for w, q in product((0, 1), (0., 0.23, 0.5, 1.)):
        kernels = row_kernels(p, 2, w)
        out = mixture(kernels, 2, w, 0.36, q)
        ref = direct_enumeration(p, 2, w, 0.36, q)
        assert np.abs(out - ref).sum() < 1e-12
    p = ideal_probabilities(3, 8, rng)
    for q in (0., 0.17, 0.5, 1.):
        kernels = row_kernels(p, 3, 2)
        out = mixture(kernels, 3, 2, 0.27, q)
        assert np.abs(out - exact_output(p, 0.27, q)).sum() < 1e-12
    print("Passed explicit-mask and full-history checks.", flush=True)


def run(sample_count=24):
    check()
    rng = np.random.default_rng(20261215)
    side, depth = 4, 8
    settings = list(product((0, 1, 2, 4, 8), (0.5, 1.0)))
    records = []
    for trial in range(sample_count):
        prob = ideal_probabilities(side, depth, rng)
        targets = {(m, q): exact_output(prob, m / 16, q) for m, q in settings}
        for width in (0, 1, 2):
            kernels = row_kernels(prob, side, width)
            for m, q in settings:
                pred = mixture(kernels, side, width, m / 16, q)
                tv = 0.5 * np.abs(pred - targets[m, q]).sum()
                records.append((trial, width, m, q, tv))
        print("Completed circuit", trial + 1, flush=True)
    path = Path(__file__).parent
    with (path / 'errors.csv').open('w', newline='') as dst:
        writer = csv.writer(dst)
        writer.writerow(['trial', 'width', 'mean_erasures', 'fill_zero', 'tv'])
        writer.writerows(records)
    for q, name in [(0.5, 'depolarizing'), (1.0, 'damping')]:
        with (path / (name + '.dat')).open('w') as dst:
            print('m tv0 se0 tv1 se1 tv2 se2', file=dst)
            for m in (0, 1, 2, 4, 8):
                values = [m]
                for w in (0, 1, 2):
                    data = [t for _, a, b, c, t in records if (a, b, c) == (w, m, q)]
                    values.extend([np.mean(data), np.std(data, ddof=1) / np.sqrt(sample_count)])
                print(*(f'{x:.10g}' for x in values), file=dst)


if __name__ == '__main__':
    run()
