"""Continuous bounds via the binomial (Bernstein) mixture and a separate global-Haar comparison."""
from analysis_tv import *
from functools import lru_cache


def binom(n,g):
    return np.array([math.comb(n,i)*(g**i)*((1-g)**(n-i)) for i in range(n+1)])


def root(b,e):
    # Variation diminishing for the Bernstein basis, or Descartes' rule
    # after substituting z=g/(1-g).
    sign=np.sign(b-e)
    sign=sign[sign!=0]
    assert sign[0]>0 and sign[-1]<0 and np.count_nonzero(np.diff(sign))==1,(e,sign)
    l,h=0.,1.
    for _ in range(61):
        t=(l+h)/2
        if binom(100,t)@b>e:l=t
        else:h=t
    return (l+h)/2


@lru_cache(None)
def restrict(n,a,b):
    # Row j is the distribution of Bin(n-j,a)+Bin(j,b).
    return np.stack([np.convolve(binom(n-j,a),binom(j,b)) for j in range(n+1)])


def slope_bounds(lower,upper,lo,hi):
    # Lower bound on -d/dgamma and d/d(1/gamma) for the whole interval.
    m=restrict(99,lo,hi)
    coef=100*(np.pad(m,((0,0),(0,1)))-np.pad(m,((0,0),(1,0))))
    slope=np.where(coef>=0,coef*lower[None,:],coef*upper[None,:]).sum(axis=1)
    qp=np.zeros(102)
    for j in range(100):
        for t,weight in enumerate([lo*lo,lo*hi,hi*hi]):
            qp[j+t]+=slope[j]*weight*math.comb(2,t)*math.comb(99,j)/math.comb(101,j+t)
    return slope.min(),qp.min()


def width(s,eps,old=False):
    low=s['oldlow' if old else 'low']
    high=s['oldhigh' if old else 'high']
    hi=root(high[:,0],eps)
    lo=min(root(z,eps) for z in low[:,:9].T)
    d=dict(epsilon=eps,left_x=1/hi,right_x=1/lo,left_gamma=lo,right_gamma=hi,bracket=1/lo-1/hi)
    if old:return d
    # For an intermediate width, V must lie between eps-up0 and eps+drop_w.
    # Compute an upper bound on the DIAMETER of the set, not its location.
    r=restrict(100,lo,hi)
    up0=(r@s['up'][:,0]).max()
    b=(r@s['drop'][:,1:9]).max()
    gain=(r@(s['drop'][:,1:9]+s['up'][:,0:1])).max()
    sg,sx=slope_bounds(s['vlow'],s['vhigh'],lo,hi)
    assert sg>0 and sx>0
    d.update(max_D0_gain=gain,max_up0=up0,max_drop=b,deriv_lower_gamma=sg,
        deriv_lower_x=sx,diameter_gamma=(up0+b)/sg,diameter_x=(up0+b)/sx)
    return d


def log_g(t):
    if t<32:return t*math.log(t)-t-math.lgamma(t+1)
    # Stirling correction avoids catastrophic cancellation.
    x=1./t
    return -.5*math.log(2*math.pi*t)-x/12+x**3/360-x**5/1260+x**7/1680-x**9/1188


def dirichlet8(m,n,a):
    if min(m,n)==1:return 0.
    t=m*n*a
    z=log_g(t)-log_g(m*a)-log_g(m*(n-1)*a)
    z+=log_g(a)+log_g((n-1)*a)-log_g(n*a)
    z+=log_g((m-1)*a)+log_g((m-1)*(n-1)*a)-log_g((m-1)*n*a)
    return (m-1)*(n-1)*a/(t+1)*math.exp(z)


def global_haar():
    v,w8,l7=[],[],[]
    z=1<<100
    for k in range(101):
        a=1<<k
        D=z//a
        V=(1-1/D)*math.exp(log_g(a)+log_g(z-a)-log_g(z)) if D>1 else 0.
        v.append(V)
        weight=0
        total=0.
        for i in range(11):
            for j in range(11):
                rest=k-i-j
                if 0<=rest<=80:
                    cnt=math.comb(10,i)*math.comb(10,j)*math.comb(80,rest)
                    weight+=cnt
                    total+=cnt*dirichlet8(1<<(10-i),1<<(10-j),a)
        assert weight==math.comb(100,k)
        w8.append(total/weight)
        # For w<=7, rank of the linearized nonconstant projection <= 3*2^80.
        # Use w-specific rank and product-remainder budgets, then take the worst.
        lower=[V]
        if D>1:
            for w in range(8):
                d=min(D-1,(10-w)*(1<<(10*(w+1))))
                rem=(9-w)*(1.5+math.sqrt(2))*d/(z+1)
                lower.append(V*(1-d/(D-1))-rem)
        l7.append(max(0,min(lower)))
    return np.array(v),np.array(w8),np.array(l7)


def solve_set(ar,guard=5.,pad=1.e-5,stretch=.2,depth=24):
    return combine([solve(ar,j,guard,pad,stretch,depth) for j in (slice(None),slice(128),slice(128,None))])


def compatibility(ar,base,v,w8):
    """Test only the scalar inequalities. No claim that these are local-circuit laws."""
    both=np.array([(math.comb(100,t)-2*math.comb(90,t)+math.comb(80,t))/math.comb(100,t)
                   for t in range(100,-1,-1)])
    d=v*both
    assert np.all(np.diff(v)<=1e-15) and np.all(d>=w8-1e-13)
    for s in (base,solve_set(ar,5,0,0)):
        assert (s['vlow']<=v+1.e-13).all() and (s['vhigh']>=v-1.e-13).all()
        for last in (d,w8):
            candidate=np.column_stack([d]*8+[last,np.zeros_like(d)])
            assert np.all(candidate>=s['low']-1.e-13)
            assert np.all(candidate<=s['high']+1.e-13)
            assert np.all(v[:,None]-candidate[:,:9]<=s['drop']+1.e-13)
            assert np.all(candidate[:,:9]-v[:,None]<=s['up']+1.e-13)
    write('compatibility_K.csv',[dict(K=k,V=v[k],both_ends_retained=both[k],
            common_D0_to_D7=d[k],case_A_D8=d[k],case_B_D8=w8[k],D9=0) for k in range(101)])
    rows=[]
    for e in (.1,.2):
        x0=1/root(d,e)
        x8=1/root(w8,e)
        assert x0<x8
        rows.append(dict(epsilon=e,case_A_direct_x=x0,case_B_w8_left_open=x0,
                         case_B_w8_right_closed=x8,case_B_w8_width=x8-x0,
                         case_B_gain_at_left=binom(100,1/x0)@(d-w8),
                         status='scalar feasibility only'))
    write('compatibility.csv',rows)


def main():
    ar=data()
    base=solve_set(ar)
    results=[]
    for name,guard,pad,stress,d in [('primary',5,1e-5,.2,24),('no_padding',0,0,0,24),
          ('five_se',5,0,0,24),('tenfold_padding',5,1e-4,.2,24),('double_nonnegative',5,1e-5,1.,24),
          ('core16',5,1e-5,.2,16),('core8',5,1e-5,.2,8)]:
        s=solve_set(ar,guard,pad,stress,d)
        for e in [.1,.2]:
            b=width(s,e)
            summary=export_grid(s,1/INV)
            entry=dict(setting=name,**b,unresolved=sum(r['wstar_%02d'%round(100*e)] is None for r in summary))
            results.append(entry)
            print(name,e,*(round(b[k],7) for k in ('left_x','right_x','diameter_x','diameter_gamma','max_D0_gain')),entry['unresolved'])
    write('widths.csv',results)
    d0err=math.sqrt(.5*10*1023/(2**100+1))
    v,w8,l7=global_haar()
    write('global_haar_by_k.csv',[dict(K=k,V=v[k],D8=w8[k],lower_w0_through_7=l7[k]) for k in range(101)])
    ctrl=[]
    slopes=[]
    for e in [.1,.2]:
        o=width(base,e,old=True)
        b=width(base,e)
        for w in range(9):
            lower,upper=base['low'][:,w],base['high'][:,w]
            sg,sx=slope_bounds(lower,upper,b['left_gamma'],b['right_gamma'])
            assert sg>0 and sx>0
            slopes.append(dict(epsilon=e,w=w,examined_x_left=b['left_x'],examined_x_right=b['right_x'],
                lower_minus_dD_dgamma=sg,lower_dD_dx=sx,sufficient_until_x=1/root(upper,e),
                excluded_above_x=1/root(lower,e)))
        xl=1/root(v,e)
        x8=1/root(w8,e)
        x7=1/root(l7,e)
        assert xl<x7<x8
        row=dict(epsilon=e,old_x_lo=o['left_x'],old_x_hi=o['right_x'],**{k:j for k,j in b.items() if k!='epsilon'},
           global_x0=xl,global_x0_err_TV=d0err,global_x7_excluded_from=x7,global_x8=x8,
           global_sure_w8_width=x8-x7,global_D0_minus_D8_at_x0=binom(100,1/xl)@(v-w8))
        ctrl.append(row)
        print(row)
    write('transition.csv',ctrl)
    write('slopes.csv',slopes)
    assert base['high'][:,0].max()<.50
    compatibility(ar,base,v,w8)
    # Reproducibility at the original points.
    for which,sl in [('tx1',slice(128)),('tx2',slice(128,None))]:
        s=solve(ar,sl)
        a=export_grid(s,1/INV)
        print(which,[sum(r['wstar_'+h] is not None for r in a) for h in ('10','20','50')])


if __name__=='__main__':
    main()
