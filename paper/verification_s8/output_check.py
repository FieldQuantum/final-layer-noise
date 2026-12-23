"""Independent CPU recomputation of the w=2 output TV curves and observable biases.
Run from the folder containing numerics/results. No GPU or simulation framework is used.
"""
import json
import numpy as np
from functools import reduce
from multiprocessing import Pool
from channel_check import circ

# The first and last rows have 16 possible values each. In the middle
# two rows, digit 2 is a wildcard denoting an unobserved bit.
pop=np.array([i.bit_count() for i in range(65536)])
idx=np.arange(65536)
obs=np.stack([1-2*(pop[(idx>>8)&idx]%2),np.sign(8-pop)])
def summary(seed):
    p=np.abs(circ(seed,4,8).reshape(16,256,16))**2
    # Form all the middle-row marginals by appending the sum 0+1 to each binary axis.
    x=p.transpose(1,0,2).copy()
    for _ in range(8):
        z=x.reshape(2,-1,256)
        x=np.concatenate([z,(z[0]+z[1])[None]],axis=0).transpose(1,0,2).copy()
    x=x.reshape(-1,16,16)
    # At w=2 the first and last retained rows are independent conditional
    # on the observed bits in the two middle rows. Apply the outer noise last.
    y=x.sum(2,keepdims=True)*x.sum(1,keepdims=True)/x.sum((1,2),keepdims=True)
    diff=x-y
    assert abs(diff.sum((1,2))).max()<1.e-12
    return diff.reshape(3**8,-1)
def compress(diff,g,q):
    a=np.array([[1-g,0,g*q],[0,1-g,g*(1-q)]])
    b=reduce(np.kron,[a]*4)
    c=reduce(np.kron,[(1-g)*np.eye(2)+g*np.array([[q],[1-q]])]*4)
    z=b@diff.reshape(81,-1)
    z=(b@z.reshape(16,81,256)).reshape(256,16,16)
    return (c@z@c.T).transpose(1,0,2).reshape(-1)
def work(seed):
    diff=summary(seed)
    table=datac if seed<6000000 else datab
    out=[]
    for row in table:
        channel=row['channel']
        q={'amp_damping':1.0,'gen_amp_damping_s08':0.8}.get(channel,0.5)
        g=row.get('gamma_eff',row.get('ng',0)/16.)
        e=compress(diff,g,q)
        assert abs(e.sum())<1.e-11
        out.append([np.abs(e).sum()/2,*abs(obs@e)])
    return out
def get(f):
    return json.load(open('numerics/results/'+f+'.json'))
datab=[e for e in get('exp7b_channels_256c') if e['w']==2 and e['channel']!='tilted_ad_pi3']
datac=[e for e in get('exp4c_exact_cor2') if e['w']==2]
if __name__=='__main__':
    with Pool(4) as pool:
        for name,seed,count,table,keys in [('S11c',800000,64,datac,['tv','bias_pair','bias_mag']),('S11b',6000000,256,datab,['tv_out'])]:
            results=np.array(pool.map(work,range(seed,seed+count),chunksize=2))
            for i,k in enumerate(keys):
                y=results[:,:,i]
                print(name,k,'circuits',count,'points',len(table),'max abs discrepancy of means',max(abs(y.mean(0)-[e[k+'_mean'] for e in table])),'of SEs',max(abs(y.std(0,ddof=1)/count**0.5-[e[k+'_se'] for e in table])),flush=True)
