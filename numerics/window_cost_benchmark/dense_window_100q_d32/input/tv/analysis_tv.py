"""Mean conditional TV intervals and inverse-noise transition widths, 10x10 d=32.
All finite Monte Carlo margins below describe sensitivity, not formal coverage."""
import csv,gzip,json,math
from pathlib import Path
import numpy as np
from baseline import SURV,noise_mix,bounds_by_k,INV,EPS,select,BLOCKS
ROOT=Path(__file__).resolve().parent
RAW=ROOT/'raw'
OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)
M=1080*15
NF=14


def write(name,rows):
    with (OUT/name).open('w',newline='') as f:
        out=csv.DictWriter(f,fieldnames=list(rows[0]))
        out.writeheader()
        out.writerows(rows)


def data():
    old=np.load(RAW/'support_moments.npz')['moments']
    span=np.zeros((256,10,101))
    cross=np.zeros_like(span)
    for n in [1,2]:
        with gzip.open(RAW/f'tx{n}.csv.gz','rt') as f:
            for r in csv.DictReader(f):
                if r['stat']=='single':
                    span[int(r['batch']),int(r['hi'])-int(r['lo']),int(r['weight'])]+=int(r['count'])/262144
        with gzip.open(RAW/f'cross_tx{n}.csv.gz','rt') as f:
            for r in csv.DictReader(f):
                assert int(r['n'])==16384
                cross[int(r['batch']),int(r['max_span']),int(r['weight'])]+=int(r['count'])/(16384*M*M)
    span=np.cumsum(span,axis=1)@SURV
    np.testing.assert_allclose(span[:,9],old[:,0],atol=1e-14,rtol=1e-12)
    cross=np.cumsum(cross,axis=1)@SURV
    frame=np.concatenate([np.loadtxt(RAW/f'frame_tx{n}.csv.gz',delimiter=',',skiprows=1)
                 for n in (1,2)]).reshape(256,NF+1,4,10)
    assert np.all(frame[:,:,2,3]==24) and np.all(frame[:,:,2,1]==4096)
    assert np.all(frame[:,0,0,0]==np.arange(256))
    return old,span,cross,frame


def gamma_consts(k):
    r=2**k
    c=math.exp(r*math.log(r)-r-math.lgamma(r+1))
    # upper regularized gamma(r,r) by backwards recurrence, all terms positive
    term=c
    vals=[]
    for i in range(r-1,-1,-1):
        term*=(i+1)/r
        vals.append(term)
    F=1-math.fsum(vals)
    J=F*(1-F)/c
    return r,c,F,J


def stats(x):
    return x.mean(axis=0),x.std(axis=0,ddof=1)/math.sqrt(len(x))


def solve(arrays,subset=slice(None),guard=5.,pad=1.e-5,stretch=.2,depth=24):
    old,span,cross,frame=[x[subset] for x in arrays]
    m,se=stats(old)
    orig_l,orig_u,orig_d,vlo,vhi=bounds_by_k(m,se,guard,pad)
    q,qse=stats(span)
    c2,cse=stats(cross)
    # Use the legacy absolute margin once per aggregate Fourier observable.
    sig2=(q+guard*qse+pad)[:9,:].T
    sig2[-1,:]=0
    # Taylor remainder of the row product around the uniform density.
    rem=sig2*np.arange(9,0,-1)[None,:]*(1.5+math.sqrt(2))
    # Exact first step is 1 block, 9-w products are appended.
    # For w=8, both means conditionally equal C. Use a sharper small-C split.
    hi=m+guard*se+pad
    A,B,C=[hi[BLOCKS.index(t)+2] for t in [(0,8),(1,9),(1,8)]]
    for a in (.45,.5,.55,.6,.65,.70,.75,.8,.85,.90):
        rem[:,8]=np.minimum(rem[:,8],np.sqrt(A*B)/(2*a)+2*a*C/(1-a)**2)
    delta=np.minimum(orig_d[:,:9],.5*np.sqrt(sig2)+rem)
    pos=delta.copy()
    f,fs=stats(frame[:,:,depth//8-1,4:])
    # The indicator test uses the same 24 central layers as cross.cpp,
    # even when the independent V bound uses a different gate subset.
    ref,refse=stats(frame[:,:,2,4:])
    audit=[]
    for k in range(NF+1):
        r,c,F,j=gamma_consts(k)
        v,z,H=f[k,:3]
        vup,zup=(f[k,:2]+guard*fs[k,:2])*(1+stretch)
        hmargin=guard*fs[k,2]+stretch*abs(H)
        error=.5*(1-c)*math.sqrt(vup)+r*c*(math.sqrt(zup)+hmargin)
        center=c+r*c*H
        vlo[k]=max(vlo[k],center-error)
        vhi[k]=min(vhi[k],center+error)
        # Upper bound on V-D8, using the Stein equation for the indicator.
        # Only w=8 needs the cross term. Do not treat unseen rare cross events
        # at other w as evidence of zero error.
        vv=(c2[8,k]+guard*cse[8,k])*(1+stretch)
        assert c2[8,k]>0
        d=math.sqrt(sig2[k,8])
        v8,z8=(ref[k,:2]+guard*refse[k,:2])*(1+stretch)
        b1=d*(j+1-F)*math.sqrt(v8)
        b2=d*2*r*F*math.sqrt(z8)
        b3=2*j*math.sqrt(vv)
        pos[k,8]=min(delta[k,8],b1+b2+b3+rem[k,8])
        audit.append(dict(K=k,r=r,gamma_reference_tv=c,frame_center=center,frame_halfwidth=error,
                          Vlow=vlo[k],Vhigh=vhi[k],trace_var=v,trace_se=fs[k,0],
                          radial_sq=z,radial_sq_se=fs[k,1],radial_mean=H,radial_mean_se=fs[k,2],
                          sigma8_sq=q[8,k],sigma8_sq_se=qse[8,k],cross8_sq=c2[8,k],cross8_se=cse[8,k],
                          trace_term=b1,radial_term=b2,cross_term=b3,remainder=rem[k,8],
                          max_drop_8=pos[k,8],old_max_drop_8=orig_d[k,8]))
    assert (vlo<=vhi+1.e-12).all()
    lower=orig_l.copy()
    upper=orig_u.copy()
    lower[:,:9]=np.maximum(lower[:,:9],vlo[:,None]-pos)
    upper[:,:9]=np.minimum(upper[:,:9],vhi[:,None]+delta)
    assert np.all(lower<=upper+1e-10)
    return dict(low=lower,high=upper,vlow=vlo,vhigh=vhi,drop=pos,up=delta,
                oldlow=orig_l,oldhigh=orig_u,audit=audit)


def combine(solutions):
    a=solutions[0]
    output={}
    for key in a:
        if key=='audit':continue
        reduce=np.minimum if key in ('low','vlow','oldlow') else np.maximum
        output[key]=reduce.reduce([b[key] for b in solutions])
    return output


def decide(sol,g):
    weights=noise_mix(g)
    ans={key:weights@x for key,x in sol.items() if key!='audit'}
    return ans


def export_grid(sol,g):
    ev=decide(sol,g)
    points=[]
    for i,gi in enumerate(g):
        ls,us=ev['low'][i],ev['high'][i]
        ref_l,ref_u=ev['oldlow'][i],ev['oldhigh'][i]
        vals=dict(inverse_gamma=1/gi,gamma=gi,p=gi/2,
                  Vlo=ev['vlow'][i],Vhi=ev['vhigh'][i],
                  D0_lower=ls[0],D0_upper=us[0],D8_lower=ls[8],D8_upper=us[8],
                  min_D0_to_D8_lower=min(ls[:9]),max_D0_minus_D1_to_D7=ev['up'][i,0]+max(ev['drop'][i,1:8]),
                  min_D0_minus_D8=-ev['drop'][i,0]-ev['up'][i,8],
                  max_D0_minus_D8=ev['up'][i,0]+ev['drop'][i,8])
        for w in range(10):
            vals.update({f'L{w}':ls[w],f'U{w}':us[w]})
        for e in EPS:
            j,k=select(ls,us,e)
            r,s=select(ref_l,ref_u,e)
            key='%02d'%round(e*100)
            vals.update({'first_possible_'+key:j,'sufficient_'+key:k,'wstar_'+key:j if k==j else None,
                         'old_wstar_'+key:r if s==r else None})
        points.append(vals)
    return points


if __name__=='__main__':
    ar=data()
    pool=solve(ar)
    sol=combine([pool,solve(ar,slice(128)),solve(ar,slice(128,None))])
    write('by_K.csv',pool['audit'])
    orig=export_grid(sol,1/INV)
    write('original_grid.csv',orig)
    write('diagnostic_points.csv',export_grid(sol,1/np.array([20.,21.55,25.,40.,45.,48.4,50.])))
    for a in orig:
        if 15<=a['inverse_gamma']<=100:
            print('x=%6.2f  D0=%.5f..%.5f D8=%.5f..%.5f maxgain8=%.5f  %s %s'%
                 (a['inverse_gamma'],a['D0_lower'],a['D0_upper'],a['D8_lower'],a['D8_upper'],
                  a['max_D0_minus_D8'],a['wstar_10'],a['wstar_20']))
    for e in ['10','20','50']:
        print(e,sum(a['wstar_'+e]!=None for a in orig))
    grid=export_grid(sol,np.linspace(.06,.006,5401))
    write('fine_grid.csv',grid)
    for e in ('10','20'):
        b=[x['inverse_gamma'] for x in grid if x['wstar_'+e]==None]
        print(e,min(b),max(b))
