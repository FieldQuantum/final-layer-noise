"""Independent calculation of output TV on three 4-site rows with a one-row window.
A and C are conditionally independent in the window approximation once
the retained variables in B are fixed. Sum over just 16 masks of B and
apply local output maps to A and C. No GPU, no ternary transition kernels.
"""
import numpy as np, json, itertools
from sim_check import draw4, on2
from functools import reduce
def circ(seed,ny=3,d=6):
    rng=np.random.default_rng(seed)
    z=np.zeros([2]*(ny*4),complex);z.flat[0]=1
    for t in range(d):
        for q in range(4*ny):
            r,c=divmod(q,4)
            if t%4<2 and c%2==t%2 and c<3:
                z=on2(z,q,q+1,draw4(rng))
            if t%4>=2 and r%2==t%2 and r<ny-1:
                z=on2(z,q,q+4,draw4(rng))
    return z
def apply_to_rows(p,w):
    return (w@p.transpose(1,0,2).reshape(16,-1)).reshape(16,16,16).transpose(1,0,2)
def outside(p,w):
    return (w@p.transpose(1,0,2)@w.T).transpose(1,0,2)
def reduced_error(psi,name,g):
    basis=np.eye(2);q=.5
    if name=='amp_damping':q=1
    if name=='gen_amp_damping_s08':q=.8
    if name=='z_dephasing':g=0
    if name=='tilted_ad_pi3':
        # Measure the component of the damped Bloch vector along z.
        v=np.array([np.sqrt(3)/2,.5])
        mx,mz=np.sqrt(1-g)*np.array([0,1])+((1-g)-np.sqrt(1-g))*v[1]*v
        effect=((1+g*v[1])*np.eye(2)+np.array([[mz,mx],[mx,-mz]]))/2
        lam,vec=np.linalg.eigh(effect)
        basis=vec[:,::-1].T
        g=1-np.ptp(lam);q=lam[0]/g if g>1.e-14 else 0.5
    rot=reduce(np.kron,[basis]*4)
    p=abs(apply_to_rows(outside(psi.reshape(16,16,16),rot),rot))**2
    f=np.array([[q],[1-q]])
    channel=reduce(np.kron,[(1-g)*np.eye(2)+g*f]*4)
    # Average over randomization of the two outside rows before conditioning.
    x=outside(p,channel)
    exact=apply_to_rows(x,channel)
    approx=np.zeros_like(exact)
    for lost in itertools.product((0,1),repeat=4):
        wt=g**sum(lost)*(1-g)**(4-sum(lost))
        if wt==0:continue
        marg=reduce(np.kron,[np.ones((1,2)) if s else np.eye(2) for s in lost])
        fill=reduce(np.kron,[f if s else np.eye(2) for s in lost])
        t=x.transpose(1,0,2).reshape(16,256)
        joint=(marg@t).reshape(-1,16,16)
        prod=joint.sum(2,keepdims=True)*joint.sum(1,keepdims=True)/joint.sum((1,2),keepdims=True)
        approx+=wt*(fill@prod.reshape(-1,256)).reshape(16,16,16).transpose(1,0,2)
    assert abs(exact.sum()-1)<1e-11 and abs(approx.sum()-1)<1e-11
    return .5*abs(exact-approx).sum()
if __name__=='__main__':
    entries=json.load(open('numerics/results/exp7b_kraus_verify_3x4.json'))
    vals=[]
    for s in range(6050000,6050032):
        z=circ(s)
        vals.append([reduced_error(z,e['channel'],e['gamma']) for e in entries])
    diff=np.mean(vals,axis=0)-[e['tv_out_kraus_mean'] for e in entries]
    print('3x4: 32 circuits, 24 channel/parameter means, max error',abs(diff).max())
    for q,l in zip(entries,diff): print(q['channel'],q['gamma'],round(q['gamma_eff'],5),round(q['q'],5),round(q['tv_out_kraus_mean'],6),round(l,7))
    vals4=[]
    for s in range(6000000,6000256):
        x=abs(circ(s,4,8).reshape(16,256,16))**2
        y=x.sum(0,keepdims=True)*x.sum(2,keepdims=True)/x.sum((0,2),keepdims=True)
        vals4.append(.5*abs(x-y).sum())
    reference=[e['tv_out_mean'] for e in json.load(open('numerics/results/exp7b_channels_256c.json')) if e['gamma']==0 and e['w']==2]
    print('4x4: 256 circuits at gamma=0, w=2, output TV',np.mean(vals4),'max error',np.max(np.abs(reference-np.mean(vals4))))
