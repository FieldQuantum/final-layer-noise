"""Independent exhaustive/analytic audit, for all nominal rows with <=24 sites."""
import math,json,collections,csv
import numpy as np
from report import OUT,cfg,paths,csvout,records
import analytic

def table(length):
    lookup=np.array([x.bit_count() for x in range(1<<length)],dtype=np.int64)
    return lookup,np.arange(1<<length,dtype=np.int64)

def exhaustive(d):
    k=d['k'];layers,f,t,cone=paths.setup(k)
    H,T=len(f),len(t)
    assert H+T<=24
    rep=d['reps'][0]
    # Already proven cases include every mask via exact integer coefficients.
    if all(z['exact'] for z in rep['strata']):
        return [p['mean'] for p in rep['points']],0
    sl=H//2;lo,li=table(sl);hi,ui=table(H-sl)
    order=(hi[:,None]+lo[None,:]).ravel()
    compiled=[]
    for i in d['live']:
        ssa=d['trees'][str(i)]
        terms=analytic.compile_terms(layers,f,t,ssa)
        compact=collections.defaultdict(int)
        for M,K,m,a,b in terms:
            compact[m,a|b]+=8*M*K
            compact[m,a]-=2*M
        compiled.append([(m,a,x) for (m,a),x in compact.items() if x])
    totals=[0]*(H+T+1)
    for kept in range(1,1<<T):
        cand=[]
        for terms in compiled:
            poly=collections.defaultdict(int)
            for m,a,x in terms:
                poly[a]+=x*(2*(kept&m).bit_count()+int(not(m&(kept&-kept))))
            cap=sum(x<<a.bit_count() for a,x in poly.items())
            assert sum(abs(x)<<a.bit_count() for a,x in poly.items())<2**63
            cand.append((sum(poly.values()),cap,poly))
        bestcap=min(c[1] for c in cand)
        cheapest=None
        for low,cap,poly in cand:
            if low>bestcap:continue
            bits=np.array(list(poly),dtype=np.int64)
            v=np.array(list(poly.values()),dtype=np.int64)
            aa=1<<hi[ui[:,None]&(bits[None,:]>>sl)]
            bb=1<<lo[li[None,:]&bits[:,None]]
            tab=(aa*v)@bb
            assert int(tab[0,0])==low and int(tab[-1,-1])==cap
            cheapest=tab if cheapest is None else np.minimum(cheapest,tab)
        x=cheapest.ravel()
        # Split integer weights so every bincount is exact in binary64.
        sums=[0]*(H+1)
        assert x.min()>0
        for offset in (0,24,48):
            b=np.bincount(order,weights=(x>>offset)&0xffffff)
            assert b.max()<2**53
            for i,v in enumerate(b):sums[i]+=int(v)<<offset
        for i,v in enumerate(sums):totals[i+T-kept.bit_count()]+=v
    for r,q in zip(rep['strata'],totals):
        v=q/r['population']
        if r['exact']:assert math.isclose(r['mean'],v,rel_tol=1e-13)
        assert r['lower']*(1-1e-12)<=v<=r['upper']*(1+1e-12)
    return [math.fsum(v*g**i*(1-g)**(H+T-i) for i,v in enumerate(totals)) for g in paths.G],1<<(H+T)
def main():
    values={};count=0
    for k,j in cfg['jobs'].items():
        if j['n']>24:continue
        vals,m=exhaustive(records()[k])
        count+=m
        for g,v in zip(paths.G,vals):values[k,g]=v
        if m:print(k,m,flush=True)
    rows=[]
    for r in csv.DictReader((OUT/'window_scan.csv').open()):
        n,w,R,g=int(r['n']),int(r['w']),int(r['R']),float(r['gamma'])
        if n>24:continue
        c=math.fsum(values[f'n{n:02d}r{i:02d}w{min(w,i):02d}',g] for i in range(R))
        assert float(r['lower'])*(1-1e-12)<=c<=float(r['upper'])*(1+1e-12)
        rows.append(dict(n=n,w=w,gamma=g,p=g/2,adaptive_exact=c,
                raw_error=float(r['C_adaptive'])/c-1,cv_error=float(r['C_cv'])/c-1))
    assert len(rows)==105
    csvout('exact_small.csv',rows)
    print('additional states',count,'max relative errors',max(abs(x['raw_error']) for x in rows),max(abs(x['cv_error']) for x in rows))
if __name__=='__main__':main()
