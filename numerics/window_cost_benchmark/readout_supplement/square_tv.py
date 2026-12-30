"""Paired square Haar d=4 TV experiment. No figure or manuscript generation.

A row's conditional factors telescope to a ratio of two contiguous strips.
Evaluate each strip once and reuse it across integer windows. Monte Carlo
over exact Born samples and uniform masks conditional on K. No TN truncation.
"""
import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time

import numpy as np
import torch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from core import (BASE_SEED, draw_circuit_gates, evolve_statevector_numpy,
                  exact_log_P_and_Q_from_prob_table)
from advantage_study.run_dir1_strips_haar import RectBatchedD4ExactTVEvaluator

LOW = [0., 1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, .01]
SEED = 20261230


def square(L, c, dev):
    layers, gates = draw_circuit_gates(L, 4, c)
    # For odd L a fictitious |0> row and identity V0 gates complete the
    # last pair. It is traced out and never enters a history or the masks.
    if L % 2:
        for j in range(L):
            i = L*(L-1) + j
            layers[3].append((i, i+L))
            gates[3].append(np.eye(4, dtype=complex).reshape(2,2,2,2))
    return RectBatchedD4ExactTVEvaluator(L+L%2, L, layers, gates, dev)


def effect(ev, r, state, codes):
    # Apply all independent V0 column effects in interleaved (ket,bra)
    # ordering. Rotate each processed dimension to the end.
    b = len(codes)
    cur = ev._to_col4(state).expand(b, -1)
    for j, mats in enumerate(ev.K9[r]):
        cur = torch.bmm(cur.reshape(b, 4, -1).transpose(1, 2),
                        mats[codes[:, j]].transpose(1, 2))
    return ev._from_col4(cur.reshape(b, -1))


def strip_logs(ev, coded):
    b, L, _ = coded.shape
    logs = torch.zeros((L, L+1, b), dtype=torch.float64, device=ev.device)
    none = torch.full_like(coded[:, 0], 2)
    for lo in range(L):
        start = (lo // 2) * 2
        state = ev.sigma_uncond[start].unsqueeze(0)
        for r in range(start, L, 2):
            top = coded[:,r] if lo <= r else none
            bot = coded[:,r+1] if r+1 < L else none
            def logmass(mat):
                p = torch.sum(mat * ev.R_tail[r], dim=(1,2)).real
                return p.log()
            if r >= lo:
                logs[lo, r+1] = logmass(effect(ev, r, state, 3*top+2))
            if r+1 < L:
                mat = effect(ev, r, state, 3*top+bot)
                logs[lo, r+2] = logmass(mat)
                if r+2 < L:
                    state = ev._advance_to_next_even(r,mat)
                del mat
    ell = logs.cpu().numpy()
    # ell[lo,hi] = log P(observed rows lo through hi-1), including
    # only retained outcomes. Empty histories have log mass zero.
    if not np.isfinite(ell).all() or ell.max() > 1e-8:
        raise ArithmeticError("bad marginal mass")
    out = np.zeros((b,L))
    for w in range(L):
        for r in range(L):
            start = max(0,r-w)
            out[:,w] += ell[start,r+1] - ell[start,r]
    if not np.allclose(out[:,-1],ell[0,L],atol=1e-10,rtol=0):
        raise ArithmeticError("row telescoping failed")
    return out


def validate(dev):
    mx = 0.
    for L in (3,4):
        ev = square(L,7,dev)
        p = evolve_statevector_numpy(L,*draw_circuit_gates(L,4,7))
        rng = np.random.default_rng(338)
        xs = ev.sample_ideal_bitstrings(20, rng)[:,:L*L]
        keep = rng.random(xs.shape) >= .24
        keep[0] = True
        keep[1] = False
        code = np.where(keep,xs,2).astype(np.int64).reshape(-1,L,L)
        new = strip_logs(ev,torch.as_tensor(code,device=dev))
        for x,mask,row in zip(xs,keep,new):
            lp,lq = exact_log_P_and_Q_from_prob_table(p,L,x,mask,list(range(L)))
            mx = max(mx,abs(row[-1]-lp),max(abs(row[w]-lq[w]) for w in range(L)))
    if not mx < 1e-10:
        raise AssertionError(mx)
    print('validated all strip likelihoods vs statevectors, max error',mx,flush=True)
    return mx


def data_path(args,L,c):
    return args.out / f"L{L}_d4_c{c:02d}.npz"


def circuit(args,dev,L,c,batch,shots,ks,gammas):
    path = data_path(args,L,c)
    seed = [SEED, L, c]
    meta = dict(L=L,d=4,n=L*L,shots=shots,k=ks,gammas=gammas,seed=seed,
                gate_seed=[BASE_SEED,101,L,c],batch=batch,circuit=c,version=1)
    if path.exists():
        with np.load(path) as f:
            if json.loads(str(f['metadata'])) != meta:
                raise RuntimeError(f'incompatible checkpoint {path}')
        return
    t0 = time.monotonic()
    ev = square(L,c,dev)
    rng = np.random.default_rng(np.random.SeedSequence([*seed,1]))
    # Bound peak memory in the column sampler on shared GPUs.
    chunk = min(shots, {12:1,11:4,10:16,9:32}.get(L,100))
    xs = np.vstack([ev.sample_ideal_bitstrings(min(chunk,shots-i),rng)[:,:L*L]
                    for i in range(0,shots,chunk)])
    us = np.random.default_rng(np.random.SeedSequence([*seed,2])).random(xs.shape)
    ranks = us.argsort(axis=1).argsort(axis=1)
    masks = [ranks<k for k in ks]+[us<g for g in gammas]
    # Avoid duplicate contractions, particularly for zero-loss histories.
    z = np.where(np.array(masks),2,xs[None,:,:]).astype(np.uint8)
    unique,index = np.unique(z.reshape(-1,L*L),axis=0,return_inverse=True)
    codes = torch.as_tensor(unique,dtype=torch.long,device=dev).view(-1,L,L)
    lq = np.concatenate([strip_logs(ev,codes[i:i+batch]) for i in range(0,len(codes),batch)])
    if not np.isfinite(lq).all() or np.max(lq)>1e-8:
        raise ArithmeticError('invalid log probability')
    # Check against an independent full marginal method on a few shots.
    sel = codes[:min(batch,3)]
    pad = torch.full_like(sel[:,0],2)
    state = ev.sigma_uncond[0].unsqueeze(0).expand(len(sel),-1,-1).contiguous()
    for r in range(0,L,2):
        mat = ev._apply_v0_batched(r,state,sel[:,r],sel[:,r+1] if r+1<L else pad)
        if r+2 < L:
            state = ev._advance_to_next_even(r,mat)
    check = (ev.R_tail[r]*mat).sum((1,2)).real.log().cpu().numpy()
    err = float(np.max(abs(check-lq[:len(check),-1])))
    if not err < 1e-8:
        raise ArithmeticError(f'full probability mismatch {err}')
    logs = lq[index.reshape(-1)].reshape(len(masks),shots,L)
    tmp = path.with_suffix('.partial')
    with tmp.open('wb') as f:
        np.savez_compressed(f,metadata=json.dumps(meta),xs=xs,
                            masks_packed=np.packbits(masks,axis=-1),
                            logq=logs,full_check=err,seconds=time.monotonic()-t0)
    tmp.replace(path)
    print(f'{path.name} shots={shots} paired_sets={len(masks)} max_full_delta={err:.2g} '
          f'elapsed={time.monotonic()-t0:.2f}s peak_allocated_MiB='
          f'{torch.cuda.max_memory_allocated(dev)/2**20 if dev.type=="cuda" else 0:.0f}',flush=True)


def aggregate(args,L):
    rec = []
    for c in range(args.start,args.stop):
        with np.load(data_path(args,L,c)) as data:
            logs = data['logq']
            meta = json.loads(str(data['metadata']))
            # Expectation under the ideal marginal on retained bits.
            rec.append((-np.expm1(np.minimum(0.,logs-logs[:,:,-1:]))).mean(1))
    ds = np.stack(rec)
    ks = meta['k']
    n = L*L
    rows = []
    def add(source,k,g,tail,d):
        for w,mu in enumerate(d.mean(axis=0)):
            se = d[:,w].std(ddof=1)/np.sqrt(len(rec)) if len(rec)>1 else ''
            rows.append([L,n,4,source,k,g,tail,w,mu,se,len(rec),meta['shots']])
    for j,k in enumerate(ks):
        add('fixed_k',k,'',0.,ds[:,j])
    for g in LOW:
        weights = np.array([math.comb(n,k)*g**k*(1-g)**(n-k) for k in ks])
        tail = max(0.,1.-math.fsum(weights))
        if tail <= 1e-5:
            add('stratified','',g,tail,np.einsum('k,ckw->cw',weights,ds[:,:len(ks)]))
    for j,g in enumerate(meta['gammas']):
        add('bernoulli','',g,0.,ds[:,j+len(ks)])
    dst = args.out / f'tv_L{L}_d4.csv'
    tmp = dst.with_suffix('.part')
    with tmp.open('w',newline='') as f:
        out = csv.writer(f)
        out.writerow('L n d method k gamma missing_mass_upper w mean_conditional_TV se_circuit circuits shots_per_circuit'.split())
        out.writerows(rows)
    tmp.replace(dst)
    print('complete',dst,flush=True)


@torch.inference_mode()
def main():
    p = argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--grid',default='4,6,8,10')
    p.add_argument('--shots',type=int,default=256)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int,default=20)
    p.add_argument('--batch',type=int)
    p.add_argument('--k',default='0,1,2,3,4,5,6,8,16')
    p.add_argument('--gamma',default='0.01,0.03,0.05,0.1,0.2,0.5')
    p.add_argument('--device',default='cuda:0')
    p.add_argument('--check-only',action='store_true')
    args=p.parse_args()
    torch.set_num_threads(1)
    dev=torch.device(args.device)
    if dev.type=='cuda':
        torch.cuda.set_per_process_memory_fraction(float(os.getenv("READOUT_GPU_FRAC","0.32")),dev)
    print('device',dev,'torch',torch.__version__,'seed',SEED,flush=True)
    validate(dev)
    if args.check_only:
        return
    args.out.mkdir(parents=True,exist_ok=True)
    for L in map(int,args.grid.split(',')):
        batch=args.batch or {12:1,11:4,10:16,9:32,8:100,7:150}.get(L,256)
        ks=[k for k in map(int,args.k.split(',')) if k<=L*L]
        gs=[float(g) for g in args.gamma.split(',') if g]
        if len(set(ks))!=len(ks) or min(ks)<0 or not all(0<=g<=1 for g in gs):
            raise ValueError("mask parameters")
        for c in range(args.start,args.stop):
            circuit(args,dev,L,c,batch,args.shots,ks,gs)
        aggregate(args,L)
        if dev.type=="cuda":
            torch.cuda.empty_cache()

if __name__=='__main__':
    main()
