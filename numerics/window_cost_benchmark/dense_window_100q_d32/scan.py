"""Direct binomial reweighting on an inverse-noise grid, using existing conditional TV moment bounds."""
from pathlib import Path
import sys, csv, json, math, gzip
import numpy as np
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)
sys.path.insert(0,str(ROOT/'input/tv'))
from transition import solve_set,data,INV,EPS,root

def read(p):
    with p.open() as f:return list(csv.DictReader(f))

def write(p,rows):
    with (OUT/p).open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

def make_grid():
    ticks=np.arange(200,100001,dtype=np.int64)/100
    # An extra hundredfold increase in both unresolved regions.
    zoom1=np.arange(204000,228001,dtype=np.int64)/1.e4
    zoom2=np.arange(421000,486001,dtype=np.int64)/1.e4
    return np.unique(np.r_[ticks,zoom1,zoom2,INV])

def mixture(x,sol):
    lower=np.empty((len(x),10))
    upper=np.empty_like(lower)
    k=np.arange(101)
    c=np.array([math.comb(100,int(i)) for i in k],float)
    for a in range(0,len(x),4096):
        sl=slice(a,a+4096)
        g=1/x[sl,None]
        weights=c*(g**k)*((1-g)**(100-k))
        assert abs(weights.sum(1)-1).max()<2e-14
        lower[sl]=weights@sol['low']
        upper[sl]=weights@sol['high']
    assert np.all(lower<=upper+1e-14)
    assert np.all(upper[:,9]==0)
    return lower,upper

def select(l,u,e):
    eligible=u<=e
    sufficient=eligible.argmax(axis=1)
    lower=(l<=e).argmax(axis=1)
    # w can be the smallest iff w is not excluded and no earlier w is already sufficient.
    possible=(l<=e)&(np.arange(10)<=sufficient[:,None])
    known=possible.sum(axis=1)==1
    pick=np.empty_like(lower)
    prior=0
    for i in range(len(pick)):
        if prior<=sufficient[i]:
            prior=sufficient[i]
        else:
            good=np.flatnonzero(eligible[i]&(np.arange(10)>=prior))
            assert len(good)
            prior=good[0]
        pick[i]=prior
    assert (np.diff(pick)>=0).all()
    assert np.array_equal(sufficient,pick)  # no point changed by the order constraint
    assert np.array_equal(known,lower==sufficient)
    assert np.all(possible[np.arange(len(pick)),pick])
    assert np.all(u[np.arange(len(pick)),pick]<=e)
    assert np.array_equal(pick[known],lower[known])
    encoded=possible.astype(np.int32)@(1<<np.arange(10))
    return dict(lower=lower,upper=sufficient,known=known,pick=pick,code=encoded)

def ids(mask):
    return [i for i in range(10) if mask&(1<<i)]

def txt(mask):
    return '|'.join(map(str,ids(mask)))

def cuts(sol,e):
    # Increase x = 1/gamma. All threshold roots in the interior here are unique.
    if e==.5:
        assert sol['high'][:,0].max()<=e
        return []
    return sorted((1/root(sol[k][:,w],e),k,w) for k in ['low','high'] for w in range(9))

def band_table(sol,e,cost):
    endpoints=[2.]+[r[0] for r in cuts(sol,e)]+[1000.]
    xx=(np.array(endpoints[:-1])+endpoints[1:])/2
    l,u=mixture(xx,sol)
    a=select(l,u,e)
    r=[]
    for j,y in enumerate(xx):
        code=int(a['code'][j])
        w=int(a['pick'][j])
        if r and r[-1]['candidate_windows']==txt(code):
            r[-1]['x_end_inclusive']=endpoints[j+1]
        else:
            r.append(dict(epsilon=e,x_start=endpoints[j],include_start=int(j==0),x_end_inclusive=endpoints[j+1],
                       candidate_windows=txt(code),first_possible=min(ids(code)),w_selected=w,
                       w_star_if_unique=w if a['known'][j] else None,
                       selected_log10_real_FLOPs=cost[w]))
    return r

def test_membership(x,seq,bands):
    ix=np.searchsorted(np.array([r['x_end_inclusive'] for r in bands]),x,side='left')
    assert np.array_equal(seq['pick'],np.array([r['w_selected'] for r in bands])[ix])
    assert np.array_equal(seq['code'],np.array([sum(2**int(i) for i in r['candidate_windows'].split('|')) for r in bands])[ix])

def main():
    ar=data()
    main=solve_set(ar)
    stress=solve_set(ar,5,1e-4,.2)
    assert np.all(np.diff(main['high'],axis=0)<=1.e-12)
    assert np.all(np.diff(main['low'],axis=0)<=1.e-12)
    costs=read(ROOT/'input/windows.csv')
    cost=np.array([float(r['log10_real_flops']) for r in costs])
    np.testing.assert_allclose(cost,[math.log10(int(r['per_sample_real_flops'])) for r in costs],atol=1e-12)
    x=make_grid()
    l,u=mixture(x,main)
    sl,su=mixture(x,stress)
    report=dict(n=100,d=32,x_points=len(x),decisions=3*len(x),
                base_x_step=.01,transition_x_step=.0001,estimator='mean conditional TV',
                mode='minimum width with empirical TV upper bound <= tolerance, monotone in x',
                new_circuits=0,targets=[])
    steps=[]; intervals=[]; alternative=[]
    out=dict(inverse_gamma=x,gamma=1/x,p_flip=.5/x)
    original=read(ROOT/'input/fig4c_points.csv')
    for e in EPS:
        key='%02d'%round(e*100)
        a=select(l,u,e)
        s=select(sl,su,e)
        bands=band_table(main,e,cost)
        check=band_table(stress,e,cost)
        intervals.extend(bands)
        alternative.extend(check)
        test_membership(x,a,bands)
        test_membership(x,s,check)
        for row in original:
            if float(row['epsilon_TV'])!=e:continue
            t=float(row['inverse_gamma'])
            i=np.searchsorted(x,t)
            assert x[i]==t and a['known'][i] and int(row['w_star'])==a['pick'][i]
        w=a['pick']
        starts=np.r_[0,np.where(np.diff(w)!=0)[0]+1]
        ends=np.r_[starts[1:]-1,len(x)-1]
        short=[]
        for i,j in zip(starts,ends):
            b=[r for r in bands if r['w_selected']==w[i]]
            desc=dict(epsilon=e,w_selected=int(w[i]),x_start=b[0]['x_start'],
                     include_start=int(i==0),x_end_inclusive=b[-1]['x_end_inclusive'],
                     first_grid_x=x[i],last_grid_x=x[j],points=int(j-i+1),
                     uniquely_determined=int(a['known'][i:j+1].sum()),
                     log10_real_FLOPs=cost[w[i]])
            steps.append(desc)
            short.append([int(w[i]),desc['x_start'],desc['x_end_inclusive']])
        amb=[r for r in bands if r['w_star_if_unique'] is None]
        item=dict(epsilon=e,selection=short,
              unknown_span=[amb[0]['x_start'],amb[-1]['x_end_inclusive']] if amb else [],
              unambiguous_points=int(a['known'].sum()),ambiguous_points=int((~a['known']).sum()),
              step_order_changes=0,upper_bound_monotone=True,
              selected_w_changes_under_10x_margin=int((w!=s['pick']).sum()),
              uniquely_interior=int((a['known']&(w>0)&(w<9)).sum()))
        report['targets'].append(item)
        out['w_selected_'+key]=w
        out['w_star_if_unique_'+key]=np.where(a['known'],w,-1)
        out['candidate_windows_'+key]=a['code']
        out['log10_real_flops_'+key]=cost[w]
        out['w_selected_stress_'+key]=s['pick']
    # Change only the absolute allowance, retaining the same input circuits.
    sensitivity=[]
    for p in (0.,1.e-7,1.e-6,1.e-5,1.e-4):
        settings=solve_set(ar,5,p,.2)
        for e in EPS:
            v=band_table(settings,e,cost)
            jumps=[a for i,a in enumerate(v) if i==0 or v[i-1]['w_selected']!=a['w_selected']]
            sensitivity.append(dict(absolute_allowance=p,epsilon=e,
                   window_sequence=' -> '.join(str(a['w_selected']) for a in jumps),
                   last_x_at_zero=jumps[1]['x_start'] if len(jumps)>1 else 1000.,
                   full_above_x=jumps[-1]['x_start'] if jumps[-1]['w_selected']==9 else None,
                   intermediate_span=sum(a['x_end_inclusive']-a['x_start'] for a in v if a['w_selected'] in range(1,9))))
    write('sensitivity.csv',sensitivity)
    write('window_steps.csv',steps)
    write('candidate_intervals.csv',intervals)
    write('stress_intervals.csv',alternative)
    # No unresolved empirical optimum is filled. w_selected is separately labelled.
    names=list(out)
    lookup={int(a):txt(int(a)) for k in names if k.startswith('candidate_') for a in np.unique(out[k])}
    with (OUT/'dense_scan.csv').open('w',newline='') as f:
        z=csv.writer(f)
        z.writerow(names)
        for row in zip(*out.values()):
            r=list(row)
            for base in (3,8,13):
                if r[base+1]<0:r[base+1]=''
                r[base+2]=lookup[int(r[base+2])]
            z.writerow(r)
    # Each 101 x 10 matrix is enough to reproduce all x, without loss or interpolation.
    np.savez_compressed(OUT/'bounds_by_K.npz',L=main['low'],U=main['high'],
        Lstress=stress['low'],Ustress=stress['high'],log10_costs=cost)
    (OUT/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)

if __name__=='__main__':main()
