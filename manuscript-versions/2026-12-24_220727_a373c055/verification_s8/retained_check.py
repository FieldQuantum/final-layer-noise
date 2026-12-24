"""Independent check of retained-site errors for Fig. S11a and the AD bound in S11b."""
import json
from multiprocessing import Pool
from functools import reduce
import numpy as np
from channel_check import circ
ref=json.load(open('numerics/results/exp7b_channels_256c.json'))
channels=['depolarizing','amp_damping','gen_amp_damping_s08','tilted_ad_pi3','pauli_x_p','z_dephasing']
def table(p,mask,w):
    ax=tuple(np.where(~mask)[0])
    q=p.sum(axis=ax).reshape(tuple(2**mask.reshape(4,4).sum(1)))
    if w==2:
        approx=q.sum(0,keepdims=True)*q.sum(3,keepdims=True)/q.sum((0,3),keepdims=True)
    else:
        ab=q.sum((2,3));bc=q.sum((0,3));cd=q.sum((0,1))
        core=bc/bc.sum(1,keepdims=True)/bc.sum(0,keepdims=True)
        approx=(ab[:,:,None]*core[None])[:,:,:,None]*cd[None,None]
    return 0.5*np.abs(q-approx).sum()
def worker(seed):
    z=circ(seed,4,8)
    draws=np.random.default_rng(seed*7919+3)
    base=np.abs(z)**2
    default={}
    res=[]
    for channel in channels:
        for g in [0.,0.0625,0.125,0.25,0.375,0.5]:
            p=base
            rate=g if channel!='z_dephasing' else 0.
            cache=default
            if channel=='tilted_ad_pi3' and g>0:
                v=np.array([np.sqrt(3)/2,.5])
                mx,mz=np.sqrt(1-g)*np.array([0,1])+((1-g)-np.sqrt(1-g))*v[1]*v
                rate=1-np.hypot(mz,mx)
                t=.5*np.arctan2(mx,mz)
                R=reduce(np.kron,[np.array([[np.cos(t),np.sin(t)],[-np.sin(t),np.cos(t)]])]*4)
                psi=z.copy()
                for _ in range(4):
                    psi=(R@psi.reshape(16,-1)).T.copy()
                p=np.abs(psi.reshape(z.shape))**2
                cache={}
            for w in [1,2]:
                masks=draws.random((16,16))>=rate
                if w==2 and channel!='amp_damping':continue
                arr=[]
                for mask in masks:
                    key=(mask.tobytes(),w)
                    if key not in cache: cache[key]=table(p,mask,w)
                    arr.append(cache[key])
                res.append(np.mean(arr))
    return res
if __name__=='__main__':
    with Pool(4) as pool:
        data=np.array(pool.map(worker,range(6000000,6000256),chunksize=4))
    rows=sorted([r for r in ref if r['w']==1 or r['channel']=='amp_damping'],key=lambda r:(channels.index(r['channel']),r['gamma'],r['w']))
    for w in [1,2]:
        points=[i for i,r in enumerate(rows) if r['w']==w]
        v=data[:,points]
        print('w',w,'points',len(points),'max abs discrepancy for retained means',abs(v.mean(0)-[rows[i]['tv_ret_mean'] for i in points]).max(),'SEs',abs(v.std(0,ddof=1)/16-[rows[i]['tv_ret_se'] for i in points]).max(),flush=True)
