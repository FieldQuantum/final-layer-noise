"""Reconstruct the run tables from the portable row records."""
import collections, csv, hashlib, json, math, statistics, lzma
from functools import lru_cache
import paths
ROOT=paths.HERE
OUT=ROOT/'reproduced'
OUT.mkdir(exist_ok=True)
cfg=paths.cfg
def csvout(file,rows):
    if not rows:return
    p=OUT/file
    tmp=p.with_suffix('.pending')
    with tmp.open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    tmp.replace(p)


@lru_cache(maxsize=1)
def records():
    manifest=paths.get(ROOT/'manifest.json')
    assert manifest['engine']==cfg['engine']
    seen={}
    for name, entry in manifest['records'].items():
        raw=(ROOT/'records'/name).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==entry['sha256']
        batch=json.loads(lzma.decompress(raw))
        assert len(batch)==entry['rows']
        for k,d in batch.items():
            assert k==d['k'] and k not in seen
            assert d['bank_sig']==manifest['run_bank_signature']
            assert d['version']==manifest['run_integration_signature']
            n=cfg['jobs'][k]['n']
            assert len(d['candidates'])==49 and len(d['reps']) in (1,2)
            assert len(d['extra'])==4*((96 if n in (16,24) else 48 if n<=31 else 12)-12)
            assert sorted(map(int,d['trees']))==d['live']
            for idx,ssa in d['trees'].items():
                raw_tree=json.dumps(ssa,separators=(',',':')).encode()
                assert hashlib.sha256(raw_tree).hexdigest()==d['candidates'][int(idx)]['path_hash']
            seen[k]=d
    assert set(seen)==set(cfg['jobs']) and len(seen)==233
    assert sum(len(d['trees']) for d in seen.values())==867
    return {k:seen[k] for k in sorted(seen,key=lambda k:(cfg['jobs'][k]['host'],k))}

def row_summary(k,d,j):
    cs=d['candidates']
    refs=[r['points'][j] for r in d['reps']]
    assert all(r['gamma']==paths.G[j] for r in refs)
    assert all(all(s['exact'] for s in r['strata'] if s['k']<=2) for r in d['reps'])
    best=min(cs,key=lambda r:r['curve'][j])
    halves=[min(r['curve'][j] for r in cs if r['source']=='time_sweep' or r['bank']//6==h) for h in range(2)]
    exact=best['curve'][j]
    assert all(math.isclose(x['fixed_upper'],exact,rel_tol=2e-12) for x in refs)
    assert all(x>=exact*(1-1e-12) for x in halves)
    # Intersect deterministic intervals of the same policy, with roundoff tolerance.
    lower=max(r['lower'] for r in refs);upper=min(r['upper'] for r in refs)
    assert lower<=upper*(1+2e-12) and upper<=exact*(1+2e-12)
    if not j:assert math.isclose(lower,exact,rel_tol=1e-12)
    def avg(key):return statistics.fmean(r[key] for r in refs)
    def se(key):return math.hypot(*(r[key] for r in refs))/len(refs)
    return dict(rowkey=k,gamma=paths.G[j],fixed=exact,half_A=halves[0],half_B=halves[1],
                sweep=cs[0]['curve'][j],candidate=best['source'],hash=best['path_hash'],
                bank=best['bank'],peak_log2_bound=math.log2(best['peak_bound']),survivors=len(d['live']),
                adaptive=avg('mean'),se=se('se'),cv=avg('cv_mean'),cv_se=se('cv_se'),
                replica_A=refs[0]['mean'],replica_B=refs[-1]['mean'],
                lower=lower,upper=upper,exact_mass=refs[0]['exact_mass'])
def aggregate(n,w,j,rr):
    R=len(cfg['layouts'][str(n)]['rows'])
    items=[rr[f'n{n:02d}r{i:02d}w{min(i,w):02d}',j] for i in range(R)]
    def total(a):return math.fsum(x[a] for x in items)
    m=total('fixed');mu=total('adaptive');se=math.hypot(*(x['se'] for x in items))
    cv=total('cv');cvse=math.hypot(*(x['cv_se'] for x in items))
    a,b=total('half_A'),total('half_B')
    lo=total('lower');hi=total('upper')
    g=paths.G[j]
    spread=max(a,b)/m-1
    delta=abs(total('replica_A')-total('replica_B'))/mu
    flags=[]
    if spread>.1:flags.append('search')
    if se/mu>.05 or delta>.10:flags.append('MC')
    if mu<lo*(1-1e-10)-3*se or mu>hi*(1+1e-10)+3*se:flags.append('bounds')
    if abs(mu-cv)>3*(se+cvse)+1e-10*max(mu,cv):flags.append('control')
    if (hi-lo)/mu>.10:flags.append('wide_interval')
    return dict(n=n,cycles=32,p=g/2,gamma=g,w=w,R=R,C_fixed=m,log10_fixed=math.log10(m),
        C_adaptive=mu,SE=se,RSE=se/mu,replica_gap=delta,C_cv=cv,SE_cv=cvse,
        lower=lo,upper=hi,envelope_width_over_mean=(hi-lo)/mu,
        min_exact_mass=min(x['exact_mass'] for x in items),
        C_half_A=a,C_half_B=b,search_gap=spread,C_time_sweep=total('sweep'),
        peak_log2_bound_fixed=max(x['peak_log2_bound'] for x in items),
        n_time_sweep=sum(x['candidate']=='time_sweep' for x in items),TV_verified=0,
        flags='|'.join(flags) or 'ok')
def latest():
    rows=records()
    rr={(k,j):row_summary(k,x,j) for k,x in rows.items() for j in range(len(paths.G))}
    csvout('rows.csv',list(rr.values()))
    sweep={};selected=[]
    for n in sorted(map(int,cfg['layouts'])):
        R=len(cfg['layouts'][str(n)]['rows'])
        if any(k not in rows for k,x in cfg['jobs'].items() if x['n']==n):continue
        for w in range(1,R):
            for j,g in enumerate(paths.G):
                sweep[n,w,g]=aggregate(n,w,j,rr)
        base=sweep[n,R-1,0.]
        for w in range(1,R):
            for g in paths.G:
                r=sweep[n,w,g];full=sweep[n,R-1,g]
                r.update(C0=base['C_fixed'],fixed_over_C0=r['C_fixed']/base['C_fixed'],
                    adaptive_over_C0=r['C_adaptive']/base['C_fixed'],
                    Cfull_fixed=full['C_fixed'],fixed_over_full=r['C_fixed']/full['C_fixed'],
                    Cfull_adaptive=full['C_adaptive'],adaptive_over_full=r['C_adaptive']/full['C_adaptive'],
                    baseline_gap=base['search_gap'],full_gap=full['search_gap'])
                if max(r['baseline_gap'],r['full_gap'])>.10:
                    r['flags']=('' if r['flags']=='ok' else r['flags']+'|')+'reference_search'
        for pt in cfg['points']:
            if pt['n']!=n:continue
            w=math.floor(pt['f']*(R-1)+.5)
            selected.append(dict(id=pt['id'],**sweep[n,w,pt['gamma']]))
    assert len(sweep)==322 and len(selected)==34
    csvout('window_scan.csv',list(sweep.values()))
    csvout('primary34.csv',selected)

if __name__=='__main__':latest()
