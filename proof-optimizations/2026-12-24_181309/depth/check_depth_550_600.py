"""Scalar checks for depth-bound.tex. Python >= 3.9, standard library.

Run with python3 check_depth_550_600.py --refine for both schedules.
Omit --refine to check only the simpler 600-layer version. Exact integers and upward-rounded
rational bounds determine the tests. Floats are used for reporting.
The accompanying note gives the operator and geometric arguments.
Optional --stress runs small circuit-cut tests with NumPy.
"""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product, permutations

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")

D, L0CELL, C, HITS = 600, 1440, 280, 11000
K0 = C*L0CELL
S0 = K0*L0CELL
L0 = 2*S0
KAP, NU, GAIN, ERR = Q('.0726'), Q('2.90'), 15, 3800
L2, U2 = Q('.6931471805599453094'), Q('.6931471805599453095')
STAGES = [(867,84), (954,96), (1040,92), (1127,80), (1214,88), (1300,78)]
# threshold, p, T. Only thresholds after the first scale as x^2.
ROWS = [(10000,'.30',488), (20000,'.45',476), (40000,'.85',462),
        (100000,'1.70',442), (500000,'2.5',416), (3000000,'3.0',384),
        (30000000,'4.0',344), (150000000,'4.4',318)]
TEMPTY = 520
LOOP_L, ARC_L, CUT, SAFETY, LOSS = 72,44,Q('.34'),Q('.998'),6


# Keep these settings explicit so each call can be audited independently.
def refined_settings():
    global D,L0CELL,C,HITS,K0,S0,L0,NU,ERR,STAGES,ROWS,TEMPTY
    global LOOP_L,ARC_L,CUT,SAFETY,LOSS
    D,L0CELL,C,HITS=550,1320,140,6000
    K0=C*L0CELL
    S0=K0*L0CELL
    L0=2*S0
    NU,ERR=Q('3.79'),2100
    STAGES=[(867,128),(954,76),(1040,68),(1127,72),(1214,88),(1300,52)]
    ROWS=[(10000,'.32',448), (18000,'.49',434), (30000,'.86',428),
          (50000,'1.29',420), (100000,'1.70',406), (250000,'2.10',390),
          (1000000,'2.56',366), (4000000,'3.15',342),
          (20000000,'3.64',316), (100000000,'4.20',274)]
    TEMPTY=486
    LOOP_L, ARC_L, CUT, SAFETY, LOSS=104,56,Q('.35'),Q('.996'),9


SCALE = 10**24


def up(y):
    y = Q(y)
    return Q(-((-y.numerator*SCALE)//y.denominator), SCALE)


def exp_neg(y):
    """Upper bound on exp(-y) by a lower Taylor polynomial for exp(y)."""
    assert y >= 0
    a = total = Q(1)
    for j in range(1,48):
        a *= Q(y)/j
        total += a
    return up(1/total)


def lsmall(y):
    assert 1 <= y <= 2
    v = (Q(y)-1)/(Q(y)+1)
    a = 2*sum(v**(2*j+1)/(2*j+1) for j in range(40))
    return a, a+2*v**81/(81*(1-v*v))


def lhi(y):
    y = Q(y)
    n = 0
    while y > 2:
        y /= 2
        n += 1
    return up(n*U2+lsmall(y)[1])


def walk(N=72, R=44, parity=0):
    """Nonbacktracking walk DP with exact signed area sum x*dy.

    Vertical steps are allowed in one parity of columns. In each integer,
    digit radius+a in base 2^width contains the number of walks of area a.
    Every prefix has |area| <= N^2/4. The total number of walks at any
    length is at most 4*2.14^N, so no carry can occur. We prune only states
    unable to return to the origin by N or to a coordinate axis by R.
    """
    width, radius = (100 if N<=72 else 128), N*N//4 + 1
    assert 4*Q('2.14')**N < 2**width
    state = {(0,0,4): 1 << (radius*width)}
    step = ((1,0),(-1,0),(0,1),(0,-1))
    loops, arcs = {}, {}

    def nonnegative(z):
        z >>= width*radius
        a = []
        while z:
            a.append(z & ((1 << width)-1))
            z >>= width
        return a

    for length in range(1,N+1):
        new = defaultdict(int)
        for (x,y,last), z in state.items():
            for direction,(dx,dy) in enumerate(step):
                if direction == (last ^ 1) or (dy and (x-parity)%2):
                    continue
                X, Y = x+dx, y+dy
                cycle = parity == 0 and abs(X)+abs(Y) <= N-length
                if not cycle and min(abs(X),abs(Y)) > R-length:
                    continue
                shift = x*dy*width
                new[X,Y,direction] += z << shift if shift>=0 else z >> (-shift)
        state = new
        if parity == 0:
            loops[length] = nonnegative(sum(z for (x,y,_),z in state.items()
                                            if x == y == 0))
        if length <= R:
            horiz = sum(z for (x,y,i),z in state.items() if y==0 and i>=2)
            vert = sum(z for (x,y,i),z in state.items() if x==0 and i<2)
            arcs[length] = (nonnegative(horiz),nonnegative(vert))
    return loops, arcs


def build_pressures():
    loops, a = walk(LOOP_L,ARC_L)
    _, b = walk(ARC_L,ARC_L,1)
    assert loops[6][2] == 4  # four allowed roots for one oriented 2 by 1 box
    assert all(len(v)-1 <= l*l//16 for l,v in loops.items())
    assert all(len(row)-1 <= l*l//8 for dic in (a,b) for l,pair in dic.items()
               for row in pair)
    ans = {}
    for code,_ in STAGES:
        theta = Q(code,1000)
        w = exp_neg(theta)
        r = up(Q('2.14')*w)
        assert r < Q('.9')
        def remaining(l,row):
            i = theta*l // U2
            assert i == theta*l // L2
            return sum(row[i+1:])
        cyc = 2*r**(LOOP_L+2)/((LOOP_L+2)*(1-r*r))
        arc = r**(ARC_L+1)/(2*(1-r))
        for l in range(2,LOOP_L+1,2):
            k = remaining(l,loops[l])
            assert not k or l >= 22
            cyc += Q(2*k,l)*w**l
        for l in range(1,ARC_L+1):
            k = max(remaining(l,row) for row in a[l]+b[l])
            assert not k or l >= 11
            arc += k*w**l
        # Long arcs include endpoints at corners. The oriented boundary
        # start count is at most the perimeter.
        turn = r/(1-r)**2+r/(1-r)
        p = U2+L0**2*cyc+4*L0*arc+4*turn
        assert arc + 4*turn/L0CELL < CUT
        ans[code] = up(p)
    return ans


def check_increments():
    # In a perpendicular pair, condition on the old bits. Opposite pairs of
    # active wires are always updated together if both connectors are counted.
    count=0
    for bits in product((0,1),repeat=4):
        for con in ((),(0,),(1,),(0,1)):
            for gates in product((0,1),repeat=2):
                if len(con)==2 and gates!=(1,1):
                    continue
                old=sum(bits[j]!=bits[2+j] for j in con)
                mixed=[i for i in (0,1) if gates[i] and bits[2*i]!=bits[2*i+1]]
                m=len(mixed)
                if not m:
                    continue
                for sign in (-1,1):
                    gaps=[]
                    for newbits in product((0,1),repeat=m):
                        out=list(bits)
                        for i,val in zip(mixed,newbits):
                            out[2*i:2*i+2]=[val,val]
                        new=sum(out[j]!=out[2+j] for j in con)
                        gaps.append(m-sign*(new-old))
                    assert min(gaps)>=0
                    if m==1:
                        # <= (1+exp(-z))/2 <= sqrt((1+exp(-2z))/2)
                        assert gaps.count(0)*2<=len(gaps)
                    else:
                        # Convex chord on [0,2] bounds exp(-z*gap) from above.
                        assert sum(min(2,g) for g in gaps)>=len(gaps)
                    count+=1
    # Potential rows are indexed by the matching about to be applied.
    # Check the old coefficients and split the increment into the
    # baseline m and the two units of perpendicular signed changes.
    for order in permutations(range(4)):
        ax=[j//2 for j in order]
        alt=all(ax[i]!=ax[i-1] for i in range(4))
        phi=[(-1,0,1) if alt else ((0,0,2) if ax[i]==ax[i-1]
             else (-1,1,1)) for i in range(4)]
        for i in range(4):
            a,b,c=phi[i]
            e,f,g=phi[(i+1)%4]
            assert 1-b+e==1-c+f==0
            inc=(e,f,g)
            perp=sum(abs(t) for j,t in enumerate(inc,1) if ax[(i+j)%4]!=ax[i])
            assert perp==2 and 1-a+sum(map(abs,inc))==4
            # New sites. At most 2 units of positive initial mismatch,
            # after subtracting u on the added next-three matchings.
            assert g+max(c-1,0)<=2
            assert -1<=a and max(b,0)+max(c,0)<=2
    q=(1+exp_neg(4*KAP))/2
    lhs=4*KAP-lsmall(1/q)[0]/2
    rhs=lsmall(Q(5,4))[0]
    assert lhs<rhs and 2*KAP<rhs
    # log((1+exp(2k))/2) = k+log cosh(k) <= k+k^2/2
    assert lhi(Q(4,3))+KAP < Q('.361')
    assert lhi(Q(4,3))+KAP+KAP**2/2 < Q('.364')
    print('Pair configurations:',count,'; matching orders: 24')
    print('Tilt exponent, log(5/4), margin:',float(lhs),float(rhs),float(rhs-lhs))


def schedules():
    ps=build_pressures()
    vals={}
    y=Q('.361')*L0**2
    t=2
    for code,n in STAGES:
        th=Q(code,1000)
        p=ps[code]
        assert y>p and n%2==0
        for _ in range(n//2):
            y=up(p+(y-p)*th/(th+2*KAP))
            t+=2
            vals[t]=(y,th,p)
    print('T     baseline          pressure/base      cost       net margin')
    for lo,p0,t in ROWS+[(0,'0',TEMPTY)]:
        y,th,pr=vals[t]
        a=4+Q('.2')*t*KAP/Q('.867')**2
        b=t*KAP/(th+2*KAP+Q('.2'))
        assert Q('.2')*2<th+2*KAP
        assert a<Q('.9')*b and pr<Q('.1')*y
        gain=KAP*(D-t-LOSS)
        assert gain*NU>=GAIN
        alpha=KAP/(th+2*KAP)
        r=1-alpha
        coeff=CUT+Q('.003')+Q('.05')+Q('.364')/r*(
            Q(L0CELL+3,L0CELL)/alpha/(1+r*r)+(1+alpha)/(L0CELL*alpha**2))
        if lo:
            margin=(SAFETY*gain-Q(p0)*coeff-min(GAIN/NU,Q(GAIN*HITS,lo))
                    -max(0,y-ERR)/lo)
            assert margin>(Q('.083') if D==600 else Q('.052')),(t,float(margin))
        else:
            assert y<(2806 if D==600 else 1977)<ERR
            margin=gain*NU-GAIN
        print(f'{t:3d}   {float(y):14.4f}    {float(pr/y):12.6f} '
              f'{float(coeff):10.5f} {float(margin):12.6f}')
    return vals


def geometry():
    # ell = ceil(L0CELL * x), K = C * ell. At most two true sides.
    e=L0CELL
    s=HITS
    assert 2*(D+2+100)<e
    if D==600:
        assert Q(1,3)+Q(1,98)<1/NU
    else:
        assert NU*(1+Q(5,96)) < 4
        assert 2*(D+7)<e and e>2*10+D+7
        assert Q('2.4')*D==e
    assert (1+2*Q('.49'))*C*(e+1)*(e+4)<L0
    assert Q('.02')*K0*e>2*D and 2*s+3<Q('.49')*K0
    assert Q('.48')*S0>max(ROWS[-1][0],5*s)
    assert Q('.96')*Q(ROWS[-1][1])>4
    assert Q(ROWS[-1][1])/((2 if D==600 else 1)*e)<1-SAFETY
    assert all(Q(ROWS[j-1][1])<=Q(ROWS[j][1]) for j in range(1,len(ROWS)))
    assert Q(e+3,e)<Q('1.003') and 2*D<Q('.001')*S0
    assert 4*U2/e<Q('.003')
    assert e-D-2>2*ARC_L
    # Each failed step adds a new occupied cell. After the first crossing
    # of t=10000 use the integral, doubling only below turn*x^2.
    v=2 if D==600 else 1
    f=e if D==600 else (e-3)
    turn=3000000 if D==600 else 4000000
    initial=Q(2*s+6+v*10000,e)+Q(10000**2,4*e*f**2)
    integral=Q(0)
    for i,(lo,p,t) in enumerate(ROWS):
        hi=ROWS[i+1][0] if i+1<len(ROWS) else 2*S0
        term=(v*lhi(Q(hi,lo))+Q(hi-lo,2*f**2))/Q(p)
        integral+=term*(2 if lo<turn else 1)
    # At fixed x>=1 the integral upper bound is
    # (I + 4 v log(x)/p_min)/sqrt(x). The chosen upper envelope decreases.
    assert integral>8*v/Q(ROWS[0][1])
    if D==600:
        assert integral<Q('95.13') and initial<Q('29.18')
    else:
        assert integral<Q('48.252') and initial<Q('16.683')
    extra=Q(4)*Q('.49')*C*(e+1)/(3*turn)
    assert extra<(Q('.088') if D==600 else Q('.031'))
    total=initial+integral+extra
    print('Stopping terms:',float(initial),float(integral),float(extra))
    print('Required radius / ell:',float(total),'<',float(Q('.49')*C))
    assert total<(Q('124.40') if D==600 else Q('64.97'))<Q('.49')*C
    # At each radius there are <8K side cells. For fixed B the number
    # of subsets of size <= B is <= (1+8K)^B (pad with blanks).
    # The charge .05 B ell is inside M, before the first square root.
    K=C*(e+1)
    assert lhi(9*K)+1 < Q('.025')*e
    assert Q('.025')*e-lhi(9*K)>U2
    assert lhi(5*K**3)<50 and 3<50
    loss=ERR+100
    exponent=(Q(GAIN,16)-U2)*s-Q(5,8)*loss-lhi(15)-4*lhi(s)
    print('Joint exponent per x |W| >',float(exponent))
    assert exponent>(Q('210.45') if D==600 else Q('53.61')) and exp_neg(5)<Q('.015')


def small_walk_test():
    """Cross-check positive and negative areas by direct recursion through length 12."""
    from collections import Counter
    steps = ((1, 0), (-1, 0), (0, 1), (0, -1))
    N = 12
    for st in (0, 1):
        C, A = walk(N, N, st)
        c = Counter()

        def rec(path, index):
            if len(path) > 1:
                l = len(path) - 1
                x, y = path[-1]
                z = -sum(((b[0] - a[0]) * a[1] for a, b in zip(path, path[1:])))
                if x == y == 0:
                    c['c', l, z] += 1
                if y == 0 and index >= 2:
                    c['h', l, z] += 1
                if x == 0 and index < 2:
                    c['v', l, z] += 1
                if l == N:
                    return
            x, y = path[-1]
            for i, (u, v) in enumerate(steps):
                if v != 0 and x % 2 != st:
                    continue
                if len(path) > 1 and (x + u, y + v) == path[-2]:
                    continue
                rec(path + [(x + u, y + v)], i)
        rec([(0, 0)], 4)
        for l in range(1, N + 1):
            for j, arr in [('h', A[l][0]), ('v', A[l][1])] + ([('c', C[l])] if st == 0 else []):
                for a in range(1, N * N // 4 + 1):
                    assert c[j, l, a] == c[j, l, -a] == (arr[a] if a < len(arr) else 0)
        print('Walk check, parity', st, 'summed counts:', sum(c.values()))


def fixed_schedule_diagnostic():
    # Keep the current base spatial scales. Drop every additive pressure
    # term in this scalar recurrence, deliberately favoring small depth.
    y=Q('.361')*L0**2
    t=2
    rows=[(t,y)]
    for code,n in STAGES:
        th=Q(code,1000)
        for _ in range(n//2):
            t+=2
            y=y*th/(th+2*KAP)
            rows.append((t,y))
    for dep in ((500,550) if D==600 else (500,)):
        gap,best=min((v-KAP*(dep-t-LOSS)*NU*HITS+GAIN*HITS-ERR,t)
                     for t,v in rows if t<=dep-LOSS)
        assert gap>0
        if D==550:
            assert best==428 and gap>12471
        print('Fixed-scale diagnostic, depth',dep,'best T',best,'deficit',float(gap))


def cut_stress():
    """Optional small-instance tests. Requires NumPy."""
    import numpy as np
    import itertools
    from random import Random
    rnd = Random(246)

    def test_case(targets, order, d, sides, actual_intervals):
        H, W = targets.shape
        idx = np.arange(H * W).reshape(H, W)
        inter = actual_intervals
        B = sum(map(len, inter))

        def active(t):
            out = np.ones_like(idx, dtype=bool)
            for side, rr in enumerate(inter):
                axis = side // 2
                X = out if axis == 0 else out.T
                if side % 2:
                    X = X[::-1]
                n = sum((step // 2 == axis for step in order[t:]))
                m = d - t - n
                for lo, hi in rr:
                    first, last = (lo, hi)
                    X[:n, max(0, first - m):last + m + 1] = False
            return out.ravel()
        A = targets.ravel().copy()
        pairs = []
        # Trace the ancestors of the whole prescribed output region.
        for t in range(d, 0, -1):
            axis = order[t - 1] // 2
            parity = order[t - 1] % 2
            u = idx if axis == 0 else idx.T
            a, b = (u[parity:-1:2].ravel(), u[parity + 1::2].ravel())
            V = active(t)
            if sides[2 * axis] and parity:
                assert not (A & active(t - 1))[u[0]].any()
            if sides[2 * axis + 1] and (len(u) - parity) % 2:
                assert not (A & active(t - 1))[u[-1]].any()
            need = A[a] | A[b]
            kept = need & V[a] & V[b]
            A[a[kept]] = True
            A[b[kept]] = True
            A &= active(t - 1)
            pairs.append((a, b, kept, axis, parity, active(t - 1), active(t)))
        # Test forward leakage independently of the output ancestry.
        touched = np.zeros(H * W, dtype=bool)
        for a, b, kept, axis, parity, old, fresh in pairs[::-1]:
            assert not (touched & ~old).any()
            u = idx if axis == 0 else idx.T
            if sides[2 * axis] and parity:
                assert not touched[u[0]].any()
            if sides[2 * axis + 1] and (len(u) - parity) % 2:
                assert not touched[u[-1]].any()
            touched[a[kept]] = True
            touched[b[kept]] = True
            touched[a] = touched[b] = touched[a] | touched[b]
            assert not (touched & ~fresh).any()
        # Artificial boundaries miss no final matching edge.
        missing = targets & ~touched.reshape(H, W)
        assert missing.sum() <= 4 * B
        return 1

    def stress():
        n = 0
        for d in (4, 7, 11, 16):
            for cyc in itertools.permutations(range(4)):
                for side in ((1, 1, 1, 1), (1, 0, 0, 1), (0, 1, 1, 1), (1, 0, 1, 0), (0, 1, 1, 0), (1, 1, 0, 1)):
                    for _ in range(4):
                        order = cyc * (d // 4) + cyc[:d % 4]
                        base = (12 * d + 4) // 5
                        same = order[-1] // 2
                        spans = []
                        for axis in range(2):
                            seq = [base + rnd.randrange(3) for i in range(5)]
                            if axis == same and side[2 * axis]:
                                order = tuple((e ^ 1 if e // 2 == axis and order[-1] % 2 else e for e in order))
                            if axis == same and side[2 * axis + 1] and (sum(seq) - order[-1] % 2) % 2:
                                seq[-1] += 1
                            spans.append(np.cumsum([0] + seq))
                        H, W = [v[-1] for v in spans]
                        X = np.zeros((H, W), bool)
                        inter = [[] for _ in range(4)]
                        for i in range(len(spans[0]) - 1):
                            for j in range(len(spans[1]) - 1):
                                rr, cc = (spans[0][i:i + 2], spans[1][j:j + 2])
                                if rnd.random() < 0.38:
                                    continue
                                X[rr[0]:rr[1], cc[0]:cc[1]] = True
                                for pos, m, span in [(0, i, cc), (1, 4 - i, cc), (2, j, rr), (3, 4 - j, rr)]:
                                    if not m and side[pos]:
                                        inter[pos].append((span[0], span[1] - 1))
                        n += test_case(X, order, d, side, inter)
        print('Causal-cut and untouched-site tests:', n)

    stress()


if __name__ == '__main__':
    assert L2 < lsmall(2)[0] < lsmall(2)[1] < U2
    assert Q('1.76')+2 <= Q('2.14')*Q('1.76')
    assert 2*Q('1.76')+1 <= Q('2.14')**2
    check_increments()
    geometry()
    small_walk_test()
    schedules()
    fixed_schedule_diagnostic()
    import sys
    if '--stress' in sys.argv:
        cut_stress()
    if '--refine' in sys.argv:
        print('Checking 550 layers')
        refined_settings()
        geometry()
        schedules()
        fixed_schedule_diagnostic()
    print('PASS -- finite bounds only')
