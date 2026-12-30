"""Reproduce each independent fixed-path search budget on the same circuits."""
import math
from report import cfg, records, paths, csvout

def compute(target):
    assert target in (48, 96)
    prev = 12 if target == 48 else 48
    sizes = (8, 16, 24, 31) if target == 48 else (16, 24)
    candidates = {}
    for k, data in records().items():
        if cfg['jobs'][k]['n'] not in sizes:
            continue
        plans = data['candidates'] + data['extra'][:4*(target-12)]
        assert len(plans) == 4 * target + 1
        for i, g in enumerate(paths.G):
            def best(lo, hi):
                return min(p['curve'][i] for p in plans
                           if p['source']=='time_sweep' or lo <= p['bank'] < hi)
            candidates[k,g] = [best(lo,hi) for lo,hi in
                               ((0,prev), (0,target//2), (target//2,target), (0,target))]
    rows = []
    for n in sizes:
        R = len(cfg['layouts'][str(n)]['rows'])
        for w in range(1,R):
            for g in paths.G:
                row_values = [candidates[f'n{n:02d}r{i:02d}w{min(i,w):02d}',g] for i in range(R)]
                a,x,y,b = map(math.fsum,zip(*row_values))
                assert b<=min(a,x,y)*(1+1e-12)
                rows.append(dict(n=n,p=g/2,gamma=g,w=w,**{
                    f'original{prev}':a, f'first{target//2}':x, f'last{target//2}':y,
                    f'best{target}':b, f'excess{prev}':a/b-1, 'split_gap':max(x,y)/b-1}))
    assert len(rows)==(168 if target==48 else 84)
    csvout(f'stability{target}.csv',rows)

if __name__=='__main__':
    compute(48)
    compute(96)
