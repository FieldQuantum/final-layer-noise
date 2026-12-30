"""Exact query schedules and estimated contraction arithmetic. No synthetic reuse."""
import os
import math
from pathlib import Path
import argparse
import json
from concurrent.futures import ProcessPoolExecutor, as_completed
import time
import sys
import numpy as np

ORDER = [12,10,11,9,8,7,6,5,4]
G = [10,20,25,30,35,40,45,50]
SEED = 20261228

def amount(g):
    return 64 if g in (10,20) else (32 if g else 1)


def tasks(node):
    # Duplicate the clean calculation across hosts as a reproducibility check.
    for L in ORDER:
        yield L,0,0
    for gs,start,stop in [([10,20],0,8), ([10,20],8,32), (G[2:],0,8),
                          ([10,20],32,64), (G[2:],8,32)]:
        for a in range(start,stop,4):
            for L in ORDER:
                for j in range(a,min(stop,a+4)):
                    if (j%3==2) != (node=="tx2"):
                        continue
                    for g in gs:
                        yield L,g,j


def condition(L,g,j):
    masks = np.random.default_rng([SEED,561,L,4,j]).random(L*L) < g/100
    return tuple(map(int,np.flatnonzero(masks)))


def dest(folder,L,g,j):
    return folder/f"L{L}_g{g:02d}_m{j:03d}.json"


def calculate(task):
    out,algo,rep,L,g,j = task
    if algo=="sweep":
        from rowplan import row_cost
    else:
        from treeplan import tree_cost as row_cost
    t=time.monotonic()
    erased=condition(L,g,j)
    f=dest(out,L,g,j)
    if f.exists():
        data=json.loads(f.read_text())
        assert tuple(data['erased'])==erased and data['repeats']==rep and data['algo']==algo
        return "cached "+f.name
    # Each distinct row support incurs its own complete arithmetic cost. Only
    # optimization of the identical prefix saved across candidate w is deduped.
    rows={}
    for r in range(L):
        for u in (range(r+1) if g else [r]):
            q=row_cost(L,4,u,r,erased,repeats=rep,seed=SEED)
            assert q['retained']==sum(v not in erased for v in range(r*L,r*L+L))
            assert q['flops']>=0 and math.isfinite(q['peak_log2'])
            rows[f"{r}_{u}"]=q
    summaries={}
    for w in (range(L) if g else [L-1]):
        v=[rows[f"{r}_{min(w,r)}"] for r in range(L)]
        assert sum(x["retained"] for x in v)==L*L-len(erased)
        summaries[str(w)]=dict(flops=sum(int(x['flops']) for x in v),
            peak_log2=max(x['peak_log2'] for x in v),
            cache_elements=max(x.get('cached_right_elements',x.get('cached_elements',0)) for x in v))
    elapsed=time.monotonic()-t
    record=dict(L=L,depth=4,gamma=g/100,draw=j,erased=erased,repeats=rep,
                algo=algo,seed=SEED,rows=rows,windows=summaries,elapsed_s=elapsed)
    tmp=f.with_suffix(".part")
    tmp.write_text(json.dumps(record,allow_nan=False,default=int)+"\n")
    tmp.replace(f)
    return f"{f.name} rows={len(rows)} seconds={elapsed:.2f}"


def main():
    p=argparse.ArgumentParser()
    p.add_argument("node",choices=["tx1","tx2"])
    p.add_argument("algo",choices=["sweep","tree"])
    p.add_argument("workers",type=int)
    p.add_argument("--repeats",type=int,default=6)
    args=p.parse_args()
    out=Path('results')/args.algo
    out.mkdir(parents=True,exist_ok=True)
    jobs=[(out,args.algo,args.repeats,*t) for t in tasks(args.node)]
    assert len(set(jobs))==len(jobs)
    print(args,len(jobs),sys.version,np.__version__,flush=True)
    errs=[]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        futs={pool.submit(calculate,x):x for x in jobs}
        for i,f in enumerate(as_completed(futs)):
            try:
                print(f"{i+1}/{len(jobs)}",f.result(),flush=True)
            except Exception as ex:
                print("FAILED",futs[f],repr(ex),flush=True)
                if not errs:
                    import traceback
                    traceback.print_exc()
                errs.append(futs[f])
                if len(errs)>10:
                    for future in futs:
                        future.cancel()
                    break
    if errs:
        raise RuntimeError(f"{len(errs)} failures: {errs[:3]}")
    print("complete",len(jobs),flush=True)


if __name__=="__main__":
    main()
