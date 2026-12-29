"""Check the finite inequalities for the explicit sufficient depth in SM Sec. S11.

Run python3 verify_depth_550.py (standard library only, Python >=3.9).
No files, internet connection, or previous script required. The full run
counts walks through length 104 and can use several hundred MB of RAM.
The audit covers the finite constants, not the analytic reductions.
"""
from fractions import Fraction as F
from itertools import permutations, product
from collections import defaultdict
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

# Use the actual 550 schedule, with lengths measured in *pairs* of steps.
KAP = F(363, 5000)
D, CELL, K, S, SHELLS = 550, 1320, 184800, 243936000, 6000
SIDE = 487872000
PHASE = [(867, 64), (954, 38), (1040, 34), (1127, 36), (1214, 44), (1300, 26)]
# Start of a base interval, one hundred times its slope, T, reported lower margin in thousandths.
TABLE = [(10_000, 32, 448, 90), (18_000, 49, 434, 114),
         (30_000, 86, 428, 155), (50_000, 129, 420, 153),
         (100_000, 170, 406, 171), (250_000, 210, 390, 159),
         (1_000_000, 256, 366, 219), (4_000_000, 315, 342, 235),
         (20_000_000, 364, 316, 223), (100_000_000, 420, 274, 159)]
BITS = 120
MASK = (1 << BITS) - 1


def visit(parity, loop_bound=104, arc_bound=56):
    """Vertex recurrence, no state for the last direction.

    Encode the area -sum(y dx), as opposed to sum(x dy). Arc endpoints
    lie on the coordinate axes so the two formulas agree there. P_m(v)
    counts walks ending at a vertex v. Subtract the immediate reversals
    using P_{m-2}(v). Tangential last steps on a boundary are subtracted
    in aggregate. All such steps have zero signed area on that line.
    """
    N = max(loop_bound, arc_bound)
    assert 4 * F('2.14')**N < 1 << BITS
    prev2, prev = {}, {(0, 0): 1}
    tang_x, tang_y = 0, 0
    sum_x, sum_y = 1, 1
    off1 = off2 = 0
    loops, bx, by = {}, {}, {}

    def positive_parts(z, offset):
        assert z >= 0
        z >>= BITS * offset
        res = []
        while z:
            res.append(z & MASK)
            z >>= BITS
        return res

    for m in range(1, N + 1):
        off = (m*m)//4
        step_shift = (off - off1)*BITS
        back_shift = (off - off2)*BITS
        new = {}

        def move(z, da):
            b = step_shift + BITS*da
            return z << b if b >= 0 else z >> (-b)

        for x in range(-m, m+1):
            vertical = (x-parity) % 2 == 0
            for y in range(abs(x)-m, m-abs(x)+1, 2):
                if (abs(x)+abs(y) > loop_bound-m and
                        min(abs(x), abs(y)) > arc_bound-m):
                    continue
                z = move(prev.get((x-1, y), 0), -y) + move(prev.get((x+1, y), 0), y)
                if vertical:
                    z += (prev.get((x, y-1), 0) + prev.get((x, y+1), 0)) << step_shift
                if m >= 2:
                    # deg(v) choices at m=2, deg(v)-1 for a nonempty prefix.
                    choices = 2 + 2*int(vertical) - int(m > 2)
                    z -= (choices * prev2.get((x, y), 0)) << back_shift
                assert z >= 0
                if z:
                    new[x, y] = z
        if m <= loop_bound:
            loops[m] = positive_parts(new.get((0, 0), 0), off)
            assert len(loops[m])-1 <= (m*m)//16
        if m <= arc_bound:
            tang_x = (2*sum_x-tang_x) << step_shift
            tang_y = ((2*sum_y-tang_y) << step_shift) if parity == 0 else 0
            sum_x = sum(z for (x, y), z in new.items() if y == 0)
            sum_y = sum(z for (x, y), z in new.items() if x == 0)
            bx[m] = positive_parts(sum_x-tang_x, off)
            by[m] = positive_parts(sum_y-tang_y, off)
            assert max(len(bx[m]), len(by[m]))-1 <= (m*m)//8
        prev2, prev = prev, new
        off2, off1 = off1, off
    return loops, bx, by


def direct_small():
    """Enumerate all walks through length 12 and verify both area conventions."""
    L = 12
    for parity in (0, 1):
        counts = visit(parity, L if parity == 0 else 0, L)
        freq = defaultdict(int)

        def dfs(x, y, dx, dy, n, area):
            if n and area >= 0:
                if (x, y) == (0, 0) and not parity:
                    freq[0, n, area] += 1
                if y == 0 and dy:
                    freq[1, n, area] += 1
                if x == 0 and dx:
                    freq[2, n, area] += 1
            if n < L:
                for a, b in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
                    if (dx, dy) == (-a, -b) or (b and x % 2 != parity):
                        continue
                    dfs(x+a, y+b, a, b, n+1, area+x*b)

        dfs(0, 0, 0, 0, 0, 0)
        for typ, data in enumerate(counts):
            for m, v in data.items():
                for a in range(L*L//4+1):
                    assert (v[a] if a < len(v) else 0) == freq[typ, m, a]


def log_bounds(u):
    """Exact bracketing of log(u) for u>=1, via power-of-two reduction."""
    u = F(u)
    assert u >= 1

    def atanh2(t):
        z = (t-1)/(t+1)
        y = sum(2*z**j/j for j in range(1, 51, 2))
        return y, y + 2*z**51/(51*(1-z*z))

    j = u.numerator.bit_length()-u.denominator.bit_length()
    if u < 2**j:
        j -= 1
    assert j >= 0 and 1 <= u/2**j < 2
    c, e = atanh2(F(2))
    a, b = atanh2(u/2**j)
    return a+j*c, b+j*e


def round_hi(x, decimals=19):
    scale = 10**decimals
    return F(-((-x.numerator*scale)//x.denominator), scale)


def exp_minus_hi(x):
    # x>=0. Use e^{-x} <= (1+x/2^76)^{-2^76}.
    t = F(1)/(1+F(x, 2**76))
    for _ in range(76):
        t = round_hi(t*t, 42)
    return round_hi(t)


def order_and_connector_check():
    # Column indices are in the order (old previous, now, next, next-next).
    # For nonzero m determine the exact exponential-moment polynomial
    # in v = exp(-z). For m=1 square it to remove the square root.
    # Nonnegativity in a common Bernstein basis implies the desired
    # comparison for every 0<=v<=1. Endpoints need no approximation.
    from math import comb
    n_polys = 0
    for gates in product([False, True], repeat=2):
        for selected in range(4):
            if selected == 3 and not all(gates):
                continue
            def disagreement(s):
                return sum(int(s[j] != s[j+2]) for j in (0, 1) if (selected >> j) & 1)
            for s in product([0, 1], repeat=4):
                mix = [j for j in (0, 2) if gates[j//2] and s[j] != s[j+1]]
                m = len(mix)
                if not m:
                    continue
                for sign in [-1, 1]:
                    poly = defaultdict(F)
                    for toss in product([0, 1], repeat=m):
                        a = list(s)
                        for pos, bit in zip(mix, toss):
                            a[pos] = a[pos+1] = bit
                        deg = m-sign*(disagreement(a)-disagreement(s))
                        assert deg >= 0
                        poly[deg] += F(1, 2**m)
                    if m == 1:
                        squared = defaultdict(F)
                        for i, c in poly.items():
                            for j, b in poly.items():
                                squared[i+j] += c*b
                        poly = squared
                    # (1+v^2)/2 - poly(v), substituting v=t/(1+t).
                    # All coefficients of the difference times (1+t)^4
                    # must be nonnegative, including the endpoint t=infty.
                    assert max(poly) <= 4
                    for j in range(5):
                        b = F(comb(4, j)+(comb(2, j-2) if j >= 2 else 0), 2)
                        assert b >= sum(w*comb(4-i, j-i) for i, w in poly.items() if i <= j)
                    n_polys += 1
    assert n_polys == 192
    for seq in permutations(range(4)):
        dirs = [i % 2 for i in seq]
        alt = all(dirs[i] != dirs[i-1] for i in range(4))
        phi = [(-1, 0, 1) if alt else
               ((-1, 1, 1) if dirs[i] != dirs[i-1] else (0, 0, 2))
               for i in range(4)]
        for i, (a, b, c) in enumerate(phi):
            A, B, C = phi[(i+1)%4]
            assert 1 + A == b and 1 + B == c
            assert (1-a) + abs(A) + abs(B) + abs(C) == 4
            assert sum(abs(z) for r, z in enumerate([A, B, C], 1)
                       if dirs[i] != dirs[(i+r)%4]) == 2
            assert C + max(c-1, 0) <= 2
            assert a >= -1 and b+c <= 2
    q = (1+exp_minus_hi(4*KAP))/2
    deficit = log_bounds(F(5, 4))[0]-4*KAP+log_bounds(1/q)[0]/2
    assert deficit > F('.0000912')
    assert 2*KAP < log_bounds(F(5, 4))[0]
    assert log_bounds(F(4, 3))[1] + KAP < F('.361')
    assert log_bounds(F(4, 3))[1] + KAP + KAP*KAP/2 < F('.364')
    print('192 signed connector checks; all 24 orders. Tilt slack >=', float(deficit))


def count_and_pressure():
    loops, a, b = visit(0)
    _, c, e = visit(1, 0)
    ln2lo, ln2hi = log_bounds(2)
    ans = {}
    print('theta    Q upper bound    extra pressure / (B * ell)')
    assert F('1.76')+2 <= F('2.14')*F('1.76')
    assert 2*F('1.76')+1 <= F('2.14')**2
    for code, _ in PHASE:
        theta = F(code, 1000)
        w = exp_minus_hi(theta)
        r = F('2.14')*w
        assert r < 1
        p0, p1 = F(0), F(0)
        for m in range(1, 105):
            cut = theta*m // ln2lo
            assert cut == theta*m // ln2hi
            n0 = sum(loops[m][cut+1:])
            if n0:
                assert m >= 22 and m % 2 == 0
                p0 += F(2*n0, m)*w**m
            if m <= 56:
                n1 = max(sum(row[m][cut+1:]) for row in [a, b, c, e])
                if n1:
                    assert m >= 11
                    p1 += n1*w**m
        p0 += r**106/(53*(1-r*r))
        p1 += r**57/(2*(1-r))
        p2 = (2*r-r*r)/(1-r)**2
        side_coeff = p1+4*p2/CELL
        assert side_coeff < F('.310741') < F('.35')
        ans[code] = round_hi(ln2hi+SIDE**2*p0+4*SIDE*p1+4*p2)
        print(f'{float(theta):.3f} {float(ans[code]):17.7g} {float(side_coeff):19.10f}')
    assert all(ans[x] >= ans[y] for x, y in zip(ans, list(ans)[1:]))
    assert ans[867] < 396_500_000_000 and ans[1300] < F("69.84")
    return ans


def geometry_and_endpoints():
    assert F(12, 5)*D == CELL and K == 140*CELL
    assert (CELL + 3) < F('1.003')*CELL and CELL > D+7+2*10
    assert S == K*CELL and SIDE == 2*S
    assert F('1.98')*140*(CELL+1)*(CELL+4) < SIDE
    assert F('.02')*S > 2*D
    assert K-2*SHELLS > F('.49')*K > 2*SHELLS+3
    assert CELL-D-2 > 2*56
    assert 2*(D+2+100) < CELL and 2*(D+7) < CELL
    assert 4*log_bounds(2)[1] < F('.003')*CELL
    assert F('.48')*S > max(TABLE[-1][0], 5*SHELLS)
    assert F('4.20')/CELL < F('.004') and F('.96')*F('4.20') > 4
    assert F('3.79')*(1+F(5, 96)) < 4
    assert F('1.003')*F('.96') < F('.965')
    assert F('.035')*S > 2*D
    assert all(u[0] < v[0] and u[1] <= v[1] for u,v in zip(TABLE, TABLE[1:]))
    # Totals at x=1. Later intervals grow as x^2, so with the first
    # endpoint fixed only the first logarithmic width increases.
    rates = [(a, F(p, 100)) for a,p,_,_ in TABLE]+[(2*S, None)]
    integral = F(0)
    for (a, p), (b, _) in zip(rates, rates[1:]):
        mult = 2 if a < 4_000_000 else 1
        integral += mult * (log_bounds(F(b,a))[1] + F(b-a,2*(CELL-3)**2))/p
    assert integral < F('48.252') and F('48.252') > 8/F('.32')
    init = (2*SHELLS+6+10000+F(10**8,4*(CELL-3)**2))/CELL
    corner = 4*F('.49')*140*(CELL+1)/(3*4_000_000)
    assert init < F('16.683') and corner < F('.031')
    stop = init+integral+corner
    assert stop < F('64.97') < F('.49')*140
    kmax = 140*(CELL+1)
    assert log_bounds(18*kmax)[1]+1 < F('.025')*CELL
    assert log_bounds(5*kmax**3)[1] < 50
    gain = (F(15,16)-log_bounds(2)[1])*SHELLS-F(5*2200,8)
    gain -= log_bounds(15)[1]+4*log_bounds(SHELLS)[1]
    assert gain > F('53.61080744')
    # S11I. At x=1, y=64*2^(1/4)*exp(-12.5) and z0=y^2/64.
    y = F('.000284')
    assert 64**4*2*exp_minus_hi(F('12.5'))**4 < y**4
    assert y**2 < F(1,2)
    assert 9*y*(1+y)/(1-y)**3 < F('.003') < (25-log_bounds(2)[1]/2)/12
    print('Stopping bound',float(stop),' < 68.6; joint exponent >=', float(gain))


def end_to_end(q):
    def bound(T):
        cnt = (T-2)//2
        assert T % 2 == 0
        value = F('.361')*SIDE**2
        for code, size in PHASE:
            if not cnt:
                break
            take = min(size, cnt)
            assert value > q[code]
            th = F(code,1000)
            value = q[code]+(value-q[code])*(th/(th+2*KAP))**take
            cnt -= take
        assert not cnt
        a = 4+F(1,5)*T*KAP/F('.867')**2
        b = T*KAP/(th+2*KAP+F(1,5))
        assert 10*a < 9*b and 10*q[code] < value
        alpha = KAP/(th+2*KAP)
        r = 1-alpha
        assert th+2*KAP > F('.4')
        unit = F('.403') + F('.364')/r * (F(1323,1320)/(alpha*(1+r*r))
                + (1+alpha)/(CELL*alpha**2))
        lam = KAP*(D-T-9)
        assert F('3.79')*lam >= 15
        return value, unit, lam
    print(' T    baseline Y       charge C       net slack (lower)')
    all_slacks = []
    finer = [90064,114892,155580,153794,171686,159514,219988,235174,223164,159468]
    # Upper bounds on Y and C (in thousandths for C) as printed in S11.
    printed = [(14329,4544),(29992,4317),(41204,4317),(63488,4317),
               (137354,4317),(335894,4317),(1296770,4317),(5035493,4087),
               (23319083,4087),(294031942,3859)]
    assert len(TABLE) == len(printed) == len(finer)
    for a, slope, t, val in TABLE:
        upper, cost, lam = bound(t)
        yu, cu = printed[len(all_slacks)]
        assert upper < yu and cost < F(cu,1000)
        gain = F('.996')*lam-cost*F(slope,100)
        margin = gain-min(15/F('3.79'),F(15*SHELLS,a))-max(0, upper-2100)/a
        assert margin > F(val,1000)
        assert margin > F(finer[len(all_slacks)],10**6)
        all_slacks.append((margin,t))
        print(f'{t:3d} {float(upper):15.6f} {float(cost):12.7f} {float(margin):14.9f}')
    assert min(all_slacks)[1] == 448
    base, _, lam = bound(486)
    assert base < 1977
    assert F('3.79')*lam == F('15.13347')
    print('Empty boundary: Y <=',float(base),'and decay slope =',float(F('3.79')*lam))


if __name__ == '__main__':
    direct_small()
    order_and_connector_check()
    geometry_and_endpoints()
    end_to_end(count_and_pressure())
    print('All finite checks passed. The analytic steps require a proof.')
