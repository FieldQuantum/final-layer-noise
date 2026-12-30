"""Reconcile the common-budget searches and independent cross-checks without replacing raw files."""
from report import OUT,cfg,ROOT,paths,csvout
import csv,math

def table(name):
    with (OUT/(name+'.csv')).open() as file:
        return list(csv.DictReader(file))
def key(x):return int(x['n']),int(x['w']),float(x['gamma'])

def main():
    rows={key(r):r for r in table('window_scan')}
    labels={key(r):r['id'] for r in table('primary34')}
    exact={key(r):r for r in table('exact_small')}
    stable={key(r):r for r in table('stability48')}
    stable.update({key(r):r for r in table('stability96')})
    assert len(rows)==322 and len(labels)==34 and len(exact)==105 and len(stable)==168
    def estimate(k):
        return float(exact[k]['adaptive_exact']) if k in exact else float(rows[k]['C_cv'])
    def validation(k):
        if k in stable:
            r=stable[k]
            if 'best96' in r:
                return 96,float(r['split_gap']),float(r['best96'])
            return 48,float(r['split_gap']),float(r['best48'])
        return 12,float(rows[k]['search_gap']),float(rows[k]['C_fixed'])
    scan=[];mainpoints=[]
    for k,r in rows.items():
        n,w,g=k
        R=int(r['R'])
        v=estimate(k)
        b=(n,R-1,0.);f=(n,R-1,g)
        base=estimate(b)
        assert math.isclose(base,float(r['C0']),rel_tol=1e-12)
        assert float(r['lower'])*(1-1e-11)<=v<=float(r['upper'])*(1+1e-11)
        assert v<=float(r['C_fixed'])*(1+1e-11)
        seeds,split,extended=validation(k)
        testgap=max(split,validation(b)[1],validation(f)[1])
        is_exact=k in exact or float(r['min_exact_mass'])>=1 and float(r['SE'])==0
        low,high=(v,v) if is_exact else (float(r['lower']),float(r['upper']))
        err=0. if is_exact else float(r['SE_cv'])
        raw=float(r['C_adaptive'])
        row=dict(id=labels.get(k,''),n=n,cycles=32,p=g/2,gamma=g,w=w,R=R,
            C0=base,Cwin=v,Cfull=estimate(f),Cwin_over_C0=v/base,Cwin_over_Cfull=v/estimate(f),
            log10_Cwin=math.log10(v),mask_method='exact' if is_exact else 'stratified_control_variate',
            mask_SE=err,lower=low,upper=high,relative_bound_width=(high-low)/v,
            C_fixed=r['C_fixed'],fixed_peak_log2_bound=r['peak_log2_bound_fixed'],
            raw_mc=raw,raw_RSE=r['RSE'],original_checks=r['flags'],
            stability_banks=seeds,extra_fixed_best=extended,
            check_split_gap=split,check_worst_gap_including_references=testgap,
            large_search_gap=int(testgap>.10),TV_verified=0)
        scan.append(row)
        if row['id']:mainpoints.append(row)
    assert len(mainpoints)==34
    csvout('checked_scan.csv',scan)
    csvout('checked34.csv',sorted(mainpoints,key=lambda x:(x['n'],x['p'])))
    def metrics(items):
        return dict(count=len(items),max_mask_bound_width=max(x['relative_bound_width'] for x in items),
            max_raw_mask_RSE=max(float(x['raw_RSE']) for x in items),
            max_search_gap=max(x['check_worst_gap_including_references'] for x in items),
            search_gap_gt_10pct=sum(x['large_search_gap'] for x in items),
            raw_outside_bounds=sum(not(float(rows[key(x)]['lower'])*(1-1e-10)<=x['raw_mc']<=float(rows[key(x)]['upper'])*(1+1e-10)) for x in items))
    result=dict(main=metrics(mainpoints),full_grid=metrics(scan))
    paths.emit(OUT/'metrics.json',result)
    print(result)
if __name__=='__main__':main()
