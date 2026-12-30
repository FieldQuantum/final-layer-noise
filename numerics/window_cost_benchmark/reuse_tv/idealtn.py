"""Exact ideal d=4 sampler followed by independent classical readout noise.

Open square H0,H1,V1,V0 on |0>. This is an order-flexible TN baseline,
not the row-major full-history marginal-query protocol. In even/odd row
pairs we measure two sites of a column jointly. Unread future columns of
the V1 resource form an isometry, so four squared branch norms are the
exact Born weights. The state propagated between row pairs is pure.

No truncation, no fitted FLOPs, no intermediate of size 2**(2*L) needed.
Real arithmetic counts use M*(8*K-2) for each complex linear contraction,
6*M for outer products, and 4*M for squared norms plus cumulative sampling.
Exclude RNG generation, comparisons, permutations, memory traffic, readout
postprocessing and diagnostic checks. Report cold and steady-state costs.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import core


def row_bonds(L):
    """Bond dimensions on the L+1 cuts of one H0,H1 row."""
    return [1] + [2 if c % 2 == 0 or c+2 == L else 4 for c in range(L-1)] + [1]


def ideal_cost(L, d=4):
    """Operation count for the explicit sequential sampler below."""
    if d != 4 or L < 2:
        raise ValueError("Requires L >= 2 and d = 4")
    D = 1 << L
    bonds = row_bonds(L)
    # First row evolved directly. Each other row contracts one H1
    # with the next H0 state (or the last unpaired |0>) per odd c.
    setup = (L - 1) * D * 30
    for c in range(1, L-1, 2):
        setup += (L - 1) * (2 * 2 * bonds[c+1]) * 14
    peak = max(D, 16)
    contraction = 0
    sampling = 0
    for r in range(0, L-1, 2):
        cont = r + 2 < L
        k = 2 if cont else 1
        N = D
        for c in range(L):
            i, j = bonds[c]**k, bonds[c+1]**k
            if cont:
                # Two horizontal row tensors, then one vertical V1 gate.
                setup += 4*i*j*(6 + 30)
            # Resource applied to the open bond, then a 4x4 V0.
            size = N * 2 * k * j
            contraction += size * ((8*i - 2) + 30)
            sampling += 4 * size
            peak = max(peak, size, 2*k*i*j)
            N = N * k // 2
    if L % 2:
        sampling += 4*D
    return dict(L=L, n=L*L, d=4, representation="pure_paired_column_MPS",
                setup_flops=setup, contraction_flops=contraction,
                born_sampling_flops=sampling, sample_flops=contraction+sampling,
                flops=setup+contraction+sampling, peak_complex_elements=peak,
                peak_log2=math.log2(peak))


def _row(L, r, G):
    """Exact right-isometric MPS for H1 H0 |0>.

    At odd c the open bit b from H0 is combined with A[j,t], the next
    prepared H0 pair. H1 emits p and sends (q,t) to the next column, which
    simply routes q to its output. Summing p,q,t in the doubled network
    gives delta(b,b') by unitarity and ||A||=1.
    """
    site = r*L
    tensors = [G[0,site][:,:,0,0][None,:,:]]
    for c in range(1,L-1,2):
        U = G[1,site+c]
        A = (G[0,site+c+1][:,:,0,0] if c+2<L
             else np.array([[1.],[0.]],dtype=np.complex128))
        t = A.shape[1]
        B = (U.reshape(8,2) @ A).reshape(2,2,2,t)
        tensors.append(B.transpose(2,0,1,3).reshape(2,2,2*t))
        tensors.append(np.eye(2*t, dtype=np.complex128).reshape(2*t,2,t))
    if L%2 == 0:
        tensors.append(np.eye(2,dtype=np.complex128)[:,:,None])
    return tensors


def prepare(L, circuit=0):
    layers, gates = core.draw_circuit_gates(L, 4, circuit)
    G = {(t,u): gate for t, (pairs, gs) in enumerate(zip(layers,gates))
         for (u,_),gate in zip(pairs,gs)}
    top = np.zeros((2,)*L, dtype=np.complex128)
    top.flat[0] = 1
    for t in (0,1):
        for c in range(t,L-1,2):
            x = np.moveaxis(top,(c,c+1),(0,1))
            out = G[t,c].reshape(4,4) @ x.reshape(4,-1)
            top = np.moveaxis(out.reshape(top.shape),(0,1),(c,c+1))
    steps = []
    for r in range(0,L-1,2):
        odd = _row(L, r+1, G)
        nxt = _row(L, r+2, G) if r+2<L else None
        for c, A in enumerate(odd):
            if nxt is None:
                resource = A[:,:,None,:]
            else:
                V = G[2,(r+1)*L+c].reshape(4,4)
                pair = np.einsum("ibj,lkm->bkiljm",A,nxt[c], optimize=False)
                tmp = V @ pair.reshape(4,-1)
                resource = tmp.reshape(2,2,A.shape[0]**2,A.shape[2]**2).transpose(2,0,1,3)
            steps.append((r,c,resource,G[3,r*L+c].reshape(4,4)))
    return top.reshape(-1), steps


def sample(L, prepared, rng, gamma=0., audit=None):
    """Draw one exact trajectory. Optional audit receives branch masses."""
    if not 0 <= gamma <= 1 or L > 24:
        raise ValueError("Use probability in [0,1] and L <= 24 for unnormalized weights")
    top, steps = prepared
    psi = top.reshape(1,1<<L,1)
    bits = np.empty(L*L, dtype=np.uint8)
    def choose(indices, branches):
        # Keep unnormalized amplitudes throughout. The common prefix
        # probability cancels in the categorical draw.
        mat = branches.reshape(len(branches),-1)
        p = (mat.real**2 + mat.imag**2).sum(axis=1)
        acc = np.cumsum(p)
        if not 0 < acc[-1] < np.inf:
            raise FloatingPointError("Invalid trajectory norm")
        y = int(np.searchsorted(acc,rng.random()*acc[-1],side="right"))
        if audit is not None:
            audit(indices,p,y)
        bits[list(indices)] = (y >> np.arange(len(indices)-1,-1,-1)) & 1
        return y
    for r,c,R,U in steps:
        if c == 0:
            psi = psi.reshape(1,1<<L,1)
        # State axes: emitted next-row bits, unread top bits, MPS bond.
        P, T, i = psi.shape
        k, j = R.shape[2:]
        z = psi.reshape(P*T,i) @ R.reshape(i,2*k*j)
        z = z.reshape(P,2,T//2,2,k,j).transpose(1,3,0,4,2,5)
        branches = (U @ z.reshape(4,-1)).reshape(4,P*k,T//2,j)
        site = r*L+c
        psi = branches[choose((site,site+L),branches)]
    if L%2:
        choose(tuple(range((L-1)*L,L*L)),psi.reshape(-1,1))
    if gamma:
        erase = rng.random(bits.size)<gamma
        bits[erase] = rng.integers(0,2,size=int(erase.sum()),dtype=np.uint8)
    return bits


def self_test():
    """Compare every branch along exact trajectories to independent marginals."""
    rng = np.random.default_rng(20261231)
    max_error = 0.
    n_checks = 0
    for L in (2,3,4):
        for c in (0,3,11):
            prep = prepare(L,c)
            ref = core.evolve_statevector_numpy(L,*core.draw_circuit_gates(L,4,c))
            for _ in range(12):
                mask = [slice(None)]*(L*L)
                def audit(sites,p,y):
                    nonlocal max_error, n_checks
                    for k,pk in enumerate(p):
                        for a,q in enumerate(sites):
                            mask[q] = (k >> (len(sites)-1-a)) & 1
                        exact = ref[tuple(mask)].sum()
                        max_error = max(max_error,abs(float(pk-exact)))
                        n_checks += 1
                    for a,q in enumerate(sites):
                        mask[q] = (y >> (len(sites)-1-a)) & 1
                x = sample(L,prep,rng,audit=audit)
                assert np.array_equal(x,mask)
    if max_error > 2e-12:
        raise ArithmeticError(f"Statevector disagreement {max_error}")
    return dict(comparisons=n_checks,max_abs_error=max_error)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out",type=Path)
    parser.add_argument("--L",default="4,5,6,7,8,9,10,11,12")
    a = parser.parse_args()
    print("Reference validation",self_test(),file=sys.stderr)
    results = {str(L):ideal_cost(L) for L in map(int,a.L.split(","))}
    payload = json.dumps(results,indent=2)+"\n"
    if a.out:
        a.out.parent.mkdir(parents=True, exist_ok=True)
        tmp = a.out.with_suffix(".part")
        tmp.write_text(payload)
        tmp.replace(a.out)
    else:
        print(payload,end="")


if __name__ == "__main__":
    main()
