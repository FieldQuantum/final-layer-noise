"""Numerical tables only. Per-sample arithmetic excludes path search and wall time.

Confirmatory TV uses entirely fresh Haar circuits. Earlier 20-circuit point
estimates select pilot windows and are never silently pooled with validation
data. The conservative rule uses a one-sided Student upper limit with a
Bonferroni adjustment across nontrivial windows for each (L, gamma); it is an
approximate uncertainty diagnostic, not a rigorous bound for all circuits.
Percentile intervals use independent circuit and mask resampling, preserving
mask pairing and selecting the first qualifying integer window each time.
"""
import argparse
from pathlib import Path
import csv, json, math
import numpy as np
from scipy.stats import t as student
from cost import G, amount, dest, condition

ROOT=Path(__file__).resolve().parent
OLD=ROOT.parent/'readout_supplement'
EPS=.10
HOSTS=['tx1','tx2']
SCHEMES=('sweep','tree','row_best')


def read(p):
    return json.loads(p.read_bytes())


def save(name,items):
    if not items:return
    p=ROOT/name
    f=p.with_suffix('.partial')
    with f.open("w",newline="") as h:
        w=csv.DictWriter(h,fieldnames=list(items[0]))
        w.writeheader()
        w.writerows(items)
    f.replace(p)


def tvdata(L):
    out=[]
    ids=set()
    for p in sorted(ROOT.glob(f"tx?/results/tv/L{L}_d4_c*.npz")):
        with np.load(p,allow_pickle=False) as a:
            m=json.loads(str(a['metadata']))
            assert m['circuit']>=20 and m['circuit'] not in ids
            ids.add(m['circuit'])
            assert m['gammas']==[g/100 for g in G] and m['k']==[]
            q=a['logq']
            assert q.shape==(len(G),m['shots'],L) and np.isfinite(q).all()
            out.append(-np.expm1(np.minimum(q-q[:,:,-1:],0)).mean(1))
    return np.array(out)


def pilot(L,g):
    if g not in (10,20,50):
        return None
    if L==10:
        return np.array(read(ROOT.parent/'results/tv_cache/tv_L10_d4.json')['by_gamma'][f"{g/100:.3f}"]['D_mean'])
    path=next(OLD.glob(f"tx?/results/square/tv_L{L}_d4.csv"))
    with path.open() as f:
        rows=[r for r in csv.DictReader(f) if r['method']=='bernoulli' and float(r['gamma'])==g/100]
    assert list(map(lambda r:int(r['w']),rows))==list(range(L))
    return np.array([float(r['mean_conditional_TV']) for r in rows])


def summary(a,b,L):
    # Both protocols generate identical conditionals. The implementation can
    # be chosen per row and mask before sampling; no dependence on the outputs.
    assert a['erased']==b['erased']
    cost=[]
    peak=[]
    for w in (range(L) if a['gamma'] else [L-1]):
        v=[min((s['rows'][f"{r}_{min(r,w)}"] for s in (a,b)),key=lambda t:(t['flops'],t['peak_log2'])) for r in range(L)]
        cost.append(sum(t['flops'] for t in v))
        peak.append(max(t['peak_log2'] for t in v))
    return np.array([cost,peak],float)


def records(L,g):
    sets=[]
    for j in range(amount(g)):
        h='tx1' if g==0 or j%3!=2 else 'tx2'
        paths=[dest(ROOT/h/'results'/algo,L,g,j) for algo in SCHEMES[:2]]
        if not all(p.exists() for p in paths):continue
        pair=[read(p) for p in paths]
        if not g:
            for algo,rec in zip(SCHEMES,pair):
                alt=dest(ROOT/'tx2'/'results'/algo,L,g,j)
                if alt.exists():
                    assert read(alt)['windows']==rec['windows'], ('nonmatching host result',L,algo)
        assert pair[0]['erased']==list(condition(L,g,j))
        def one(a):
            return np.array([[a['windows'][str(w)][k] for w in (range(L) if g else [L-1])]
                            for k in ('flops','peak_log2')],float)
        sets.append(np.stack([one(pair[0]),one(pair[1]),summary(*pair,L)]))
    return np.stack(sets) if sets else None


def report(final=False):
    boot_reps=20000 if final else 1000
    costs,windows,compare=[],[],[]
    if not (ROOT/'tx1/results/idealtn.json').exists() or not (ROOT/'tx2/results/idealtn.json').exists():
        if final:raise ValueError("Missing exact sampler")
        return
    pm=read(ROOT/'tx1/results/idealtn.json')
    pa=read(ROOT/'tx2/results/idealtn.json')['grids']
    for L in range(4,13):
        pure=pm[str(L)]['flops']
        assert pa[str(L)]['flops']==pure and pa[str(L)]['max_log_error']<1e-9
        with next(OLD.glob(f"tx1/results/bernoulli_cost/*/summary_L{L}.csv")).open() as f:
            old_full=float(next(csv.DictReader(f))['ideal_full_then_noise_flops'])
        ideal=records(L,0)
        fresh=tvdata(L)
        requested=64 if L==12 else 80 if L==11 else 40
        if final:assert len(fresh)==requested and ideal is not None
        for ix,g in enumerate(G):
            key=dict(L=L,n=L**2,d=4,gamma=g/100)
            a=pilot(L,g)
            oldw=int(np.argmax(a<=EPS)) if a is not None else None
            n=len(fresh)
            if n>=8:
                samples=fresh[:,ix]
                mu=samples.mean(0)
                se=samples.std(0,ddof=1)/np.sqrt(n)
                upper=np.minimum(1,mu+student.ppf(1-.05/(L-1),n-1)*se)
                w=int(np.argmax(mu<=EPS))
                u=int(np.argmax(upper<=EPS))
                assert mu[-1]==0 and u>=w
                method='fresh_complete' if n==requested else 'fresh_partial'
                for z in range(L):
                    windows.append(dict(**key,replication=method,circuits=n,shots_per_circuit=16 if L==12 else 32 if L==11 else 128,
                        w=z,tv=mu[z],se_circuit=se[z],upper95_across_windows=upper[z],old_tv=a[z] if a is not None else None,
                        pass_mean=int(mu[z]<=EPS),pass_upper=int(upper[z]<=EPS)))
            elif a is not None:
                method='pilot_only'
                mu=a
                w=oldw
                u=None
            else:
                continue
            if ideal is None:continue
            v=records(L,g)
            if v is None or len(v)<4:continue
            if final:assert len(v)==amount(g)
            completed=n==requested and len(v)==amount(g)
            rng=np.random.default_rng([20261230,772,L,g])
            if n>=8:
                circuit_counts=rng.multinomial(n,np.ones(n)/n,size=boot_reps)
                bw=np.argmax((circuit_counts@samples/n)<=EPS,axis=1)
            else:
                bw=np.full(boot_reps,w)
            M=len(v)
            mask_counts=rng.multinomial(M,np.ones(M)/M,size=boot_reps)
            for k,name in enumerate(SCHEMES):
                vals=v[:,k,0]
                pk=v[:,k,1]
                clean=ideal[0,k,0,0]
                mean=vals.mean(0)
                sd=vals.std(0,ddof=1)/np.sqrt(M)
                for z in range(L):
                    costs.append(dict(**key,scheme=name,masks=M,w=z,mean_flops=mean[z],se_mask=sd[z],
                        max_peak_log2_complex=pk[:,z].max(),fraction_largest_tensor_above_1GiB=np.mean(pk[:,z]>26.000001),
                        masked_full=mean[-1],ideal_full=clean,ideal_full_peak_log2=ideal[0,k,1,0],
                        ideal_no_reuse=old_full,ideal_paired_MPS=pure))
                # Alternative described separately: choose lowest-mean FLOP
                # admissible window rather than presuming cost monotonicity.
                opt=int(np.argmin(np.where(mu<=EPS,mean,np.inf)))
                base=min(clean,old_full)
                bc=mask_counts@vals/M
                chosen=bc[np.arange(boot_reps),bw]
                # A resample can consist solely of fully erased masks at
                # very small sizes. Leave those ratios undefined.
                valid=chosen>0
                lo,hi=np.quantile((base/chosen[valid]),[.025,.975])
                pl,ph=np.quantile((pure/chosen[valid]),[.025,.975])
                ml,mh=np.quantile(bc[valid,-1]/chosen[valid],[.025,.975])
                compare.append(dict(**key,scheme=name,ready=int(completed),TV_source=method,
                    new_circuits=n,masks=M,threshold=EPS,w_mean=w,TV=mu[w],SE_TV=se[w] if n>=8 else None,
                    upper95_at_w=upper[w] if n>=8 else None,old_w=oldw,
                    new_TV_at_old_w=mu[oldw] if n>=8 and oldw is not None else None,
                    w_conservative=u,TV_at_conservative=mu[u] if u is not None else None,
                    C_window=mean[w],SE_mask=sd[w],C_masked_full=mean[-1],C_clean_full_same_method=clean,
                    C_clean_independent=old_full,C_order_flexible_pure=pure,
                    masked_full_over_window=mean[-1]/mean[w],masked_q025=ml,masked_q975=mh,
                    clean_same_over_window=clean/mean[w],
                    best_clean_including_independent_over_window=base/mean[w],clean_q025=lo,clean_q975=hi,
                    paired_MPS_over_window=pure/mean[w],pure_q025=pl,pure_q975=ph,
                    conservative_clean_ratio=base/mean[u] if u is not None else None,
                    conservative_pure_ratio=pure/mean[u] if u is not None else None,
                    lowest_mean_cost_admissible_w=opt,C_at_lowest_mean_cost_w=mean[opt],pure_ratio_lowest_mean_cost=pure/mean[opt],
                    max_single_tensor_log2=pk[:,w].max(),bootstrap_draws=boot_reps,
                    bootstrap_fraction_w=np.mean(bw==w)))
    if final:
        assert len(compare)==9*8*3 and all(v['ready'] for v in compare)
        assert len(windows)==8*sum(range(4,13))
        assert len(costs)==3*len(windows)
    save("tv_windows.csv",windows)
    save("cost_windows.csv",costs)
    save("comparison.csv",compare)
    save("priority.csv",[v for v in compare if v['gamma']<=.2 and v['scheme']=='row_best'])
    print("TV rows",len(windows),"cost rows",len(costs),"comparisons",len(compare),
          "ready",sum(v['ready'] for v in compare),"final",final,flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--final",action="store_true")
    report(p.parse_args().final)
