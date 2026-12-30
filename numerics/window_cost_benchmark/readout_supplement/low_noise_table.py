"""Numerical uncertainty in 96-qubit window selection. No graphical output.

The optional 16*n*2^chi figure-of-merit is the existing bulk proxy, not the
finite 16x6 FLOP count. A log-linear threshold at a zero endpoint is undefined.
"""
import argparse
import csv
import json
import math
from pathlib import Path
import numpy as np


def crossing(mu, grid, eps):
    idx = next((i for i,w in enumerate(grid) if mu[w]<=eps), None)
    if idx is None or idx==0 or mu[grid[idx]]<=0:
        return None
    a,b = grid[idx-1],grid[idx]
    return a + (b-a)*math.log(eps/mu[a])/math.log(mu[b]/mu[a])


def proxy(d,w):
    if w is None or w < 1 or w >= 15:
        return None
    return 16.*96.*2.**((16+4*w) if d==4 else (20+8*w))


def table(root,d,expected,reps):
    folder = root/f"16x6_d{d}"
    summary = json.loads((folder/"summary.json").read_bytes())
    cfg = summary["config"]
    assert expected==summary["n_circuits"]
    data = []
    for c in range(expected):
        with np.load(folder/f"circuit_{c:04d}.npz") as f:
            assert json.loads(str(f["config"]))==cfg
            data.append(f["errors"].mean(1))
    data = np.stack(data)
    counts = np.random.default_rng([20261230,d,701]).multinomial(
        expected,np.full(expected,1./expected),size=reps)
    zero = data[:,0]
    for ix,row in enumerate(summary["by_gamma"]):
        g = row["gamma"]
        if row["method"]=="binomial_partial_sum":
            z = [math.comb(96,k)*g**k*(1-g)**(96-k) for k in range(13)]
            vals = np.einsum("k,ckw->cw",z,data[:,:13])
        else:
            vals = data[:,13+cfg["direct"].index(g)]
        mu = vals.mean(0)
        np.testing.assert_allclose(mu,row["mean"],rtol=1.e-12,atol=1.e-14)
        boot = (counts @ vals)/expected
        for eps in (.02,.03,.05,.10):
            w = int((mu<=eps).argmax())
            ws = (boot<=eps).argmax(1)
            w0 = (counts @ zero/expected<=eps).argmax(1)
            q = np.quantile(ws,[.025,.975], method="inverted_cdf")
            interp = crossing(mu,range(1,15),eps)
            orig = crossing(mu,[1,2,3,4,6,8,10],eps) if d==4 else None
            yield dict(n=96,depth=d,circuits=expected,shots_per_circuit=cfg["shots"],
                       gamma=g,method=row["method"],omitted_mass_upper=row.get("omitted_mass_bound",0),
                       target_last_row_mean=eps,required_integer_window=w,
                       mean_error_at_w=mu[w],se_at_w=row["se"][w],
                       mean_error_at_prev=mu[w-1] if w else None,
                       full_history_only=int(w==15),bootstrap_circuit_replicates=reps,
                       w_boot_q025=q[0],w_boot_q975=q[1],boot_fraction_same_w_as_zero=np.mean(ws==w0),
                       interpolation_positive_windows=interp,bulk_proxy_flops_interpolated=proxy(d,interp),
                       interpolation_original_d4_grid=orig,bulk_proxy_flops_original_d4_grid=proxy(d,orig))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--root",type=Path,default=Path("results/lastrow"))
    p.add_argument("--expected",type=int,default=256)
    p.add_argument("--reps",type=int,default=2000)
    p.add_argument("--out",type=Path,default=Path("results/lastrow/thresholds.csv"))
    a=p.parse_args()
    rows = [r for d in (4,6) for r in table(a.root,d,a.expected,a.reps)]
    tmp = a.out.with_suffix(".part")
    with tmp.open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    tmp.replace(a.out)
    print("Validated summaries and saved",len(rows),"rows to",a.out,flush=True)


if __name__=="__main__":
    main()
