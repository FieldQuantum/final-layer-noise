"""Depth-32 Haar TV bounds. Inputs are histograms of stabilizer supports, not TVs.
K is the number of independently replaced qubits. All row labels are zero-based.
Natural logs in KL. The reported intervals include a Monte Carlo sensitivity guard,
not a finite-sample coverage guarantee.
"""
import math, json, csv, gzip
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)
N=100
EPS=(.1,.2,.5)
# All the original gamma points plus extra resolution around the transitions.
INV=np.array([2,3,5,7.5,10,12.5,15,17.5,20,25,30,1/.03,40,50,60,75,
              85,100,125,150,200,250,1/.003,500,750,1000])
GAMMA=1/INV
# Pr[support of size j survives | K=k].
SURV=np.array([[math.comb(100-i,k)/math.comb(100,k) for k in range(101)] for i in range(101)])
BLOCKS=[(a,a+w) for w in range(9) for a in range(10-w)]


def write(name,rows):
    with (OUT/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)


def load_files():
    n_batches=256
    single=np.zeros((n_batches,10,10,101))
    pair=np.zeros((n_batches,101))
    rank=np.zeros_like(pair)
    for n in (1,2):
        with gzip.open(ROOT/f'raw/tx{n}.csv.gz','rt') as f:
            for row in csv.DictReader(f):
                i,j,count=(int(row[k]) for k in ('batch','weight','count'))
                assert 128*(n-1)<=i<128*n
                if row['stat']=='single':
                    single[i,int(row['lo']),int(row['hi']),j]+=count
                elif row['stat']=='pair':
                    pair[i,j]+=count
                else:
                    assert row['stat']=='rank'
                    rank[i,j]+=count
    B=262144
    assert np.all(rank.sum(axis=1)==B)
    assert np.array_equal(np.sum(single,axis=(1,2,3)),rank@(2.**np.arange(101)-1))
    assert np.array_equal(pair.sum(axis=1),rank@((2.**np.arange(101)-1)**2))
    assert np.all(single[:,:,:,0]==0) and np.all(pair[:,0]==0)
    all_rows=single.sum(axis=(1,2))
    # Shape (batch, full / union / contiguous blocks, K).
    hist=np.stack([all_rows,pair]+[single[:,a:b+1,a:b+1].sum(axis=(1,2)) for a,b in BLOCKS],axis=1)
    vals=(hist/B)@SURV
    assert np.all(vals[:,0]<=vals[:,1]+1.e-12)
    np.savez_compressed(OUT/'support_moments.npz',moments=vals,blocks=BLOCKS)
    return vals,rank


def noise_mix(g):
    return np.array([[math.comb(100,k)*(x**k)*((1-x)**(100-k)) for k in range(101)] for x in g])


def bounds_by_k(m,z,guard=0,floor=0.):
    # m and z contain estimates and batch standard errors.
    lo=np.maximum(0,m-guard*z-floor)
    hi=m+guard*z+floor
    hi[:,100]=0.
    mu=hi[0]
    # X = 2^|T| P(x), x uniform. E[(X-1)^2]=mu, E[(X-1)^3]=xi-mu.
    # (1-X)+ >= -(X-1)(X-1-b)^2/(1+b)^2 with b=xi/mu.
    L=lo[0]**2/np.maximum(lo[0]+hi[1],1.e-100)
    U=np.minimum(1.,.5*np.sqrt(mu))
    # For K=0,1 respectively X=Y*B with B independent of Y and distributed
    # as 4*Beta(1,3), 2*Beta(2,2). Envelopes in proof_check.py.
    for k,(b2,b3) in enumerate([(1.6,3.2),(1.2,1.6)]):
        ymin2=(1+lo[0,k])/b2
        ymax2=(1+hi[0,k])/b2
        ymax3=(1+2*hi[0,k]+hi[1,k])/b3
        if k==0:
            L[k]=max(L[k],81/256,.9375-1.08+.56*ymin2-.106*ymax3)
            U[k]=min(U[k],.32768*ymax2)
        else:
            L[k]=max(L[k],3/16,3/16+.30*(ymin2-1)-(ymax3-3*ymin2+2)/6)
            U[k]=min(U[k],.385*(ymax2-.5+.0625))
    assert (L<=U+1e-10).all()
    lower=np.zeros((101,10))
    upper=np.zeros_like(lower)
    delta=np.zeros_like(lower)
    for w in range(9):
        ids=[j+2 for j,(a,b) in enumerate(BLOCKS) if b-a==w]
        # Q has the same w+1-row marginals as P. Entropy chain rule and Jensen.
        d=np.sqrt(.5*np.log1p(hi[ids]).sum(axis=0))
        if w==8:
            A,B=hi[ids]
            C=hi[BLOCKS.index((1,8))+2]
            # Q=AB/C=(A+B-C)+(A-C)(B-C)/C. Split at C=0.6.
            d=np.minimum(d,.5*np.sqrt(A+B)+np.sqrt(A*B)/1.2+7.5*C)
        delta[:,w]=d
        lower[:,w]=np.maximum(0,L-d)
        upper[:,w]=np.minimum.reduce([np.ones(101),U+d,np.sqrt(.5*np.log1p(mu))])
    assert np.all(lower<=upper+1.e-10)
    # w=9 has zero conditional error by the chain rule. No sampled D is assigned.
    return lower,upper,delta,L,U


def select(L,U,eps):
    # No monotonicity assumption about TV in w.
    earliest=int(np.flatnonzero(L<=eps)[0])
    sufficient=int(np.flatnonzero(U<=eps)[0])
    assert earliest<=sufficient
    return earliest,sufficient


if __name__=='__main__':
    a,rank=load_files()
    m=a.mean(axis=0)
    se=a.std(axis=0,ddof=1)/np.sqrt(len(a))
    l,u,delta,q,t=bounds_by_k(m,se,5)
    b=noise_mix(GAMMA)
    print('nullities:',rank.sum(axis=0)[:12].astype(int))
    print('mu,xi,SE',m[:2,0],se[:2,0],'mu1..5',m[0,1:6])
    print('TV(Q,unif) upper K=0',delta[0])
    for g,lo,hi in zip(GAMMA,b@l,b@u):
        print(f'{g:6.4f} L8 {lo[8]:.4f} Lmin {min(lo[:9]):.4f} U0 {hi[0]:.4f}',[select(lo,hi,e) for e in EPS])
