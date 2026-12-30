"""Independent exhaustive checks for mask-adaptive contraction path selection."""
import json
import math
import random
import statistics

if __package__:
    from .adaptive import integrate, _masks
else:
    from adaptive import integrate, _masks


def direct(terms, erased, H, T):
    kept = [j for j in range(T) if not (erased >> (H+j) & 1)]
    if not kept:
        return 0
    cost = 0
    for m, k, targets, across, inner in terms:
        for j in range(H):
            if erased >> j & 1:
                if across >> j & 1:
                    m *= 2
                if inner >> j & 1:
                    k *= 2
        visits = 2*sum(1 for j in kept if targets >> j & 1)
        if not (targets >> kept[0] & 1):
            visits += 1
        cost += m*(8*k-2)*visits
    return cost


def check():
    rng = random.Random(921311)
    gammas = [0., .0002, .002, .02, .1, .2, .5, .75, 1.]
    tests = masks = strata = 0
    for H,T in [(0,0), (0,5), (1,4), (3,2), (6,3), (4,6), (8,1)]:
        n = H + T
        paths = []
        for j in range(4):
            path = []
            for _ in range(14):
                cut = rng.getrandbits(H)
                joined = rng.getrandbits(H) & ~cut
                path.append((1 << rng.randrange(1,42), 1 << rng.randrange(1,16),
                             rng.getrandbits(T), cut, joined))
            paths.append(path)
        direct_cost = [[direct(path,e,H,T) for path in paths] for e in range(1<<n)]
        masks += len(direct_cost)
        for size, draws in [(1,9), (4,12), (4,max(2,1<<n))]:
            ans = integrate(paths[:size], H,T,gammas,297,draws=draws)
            assert ans == json.loads(json.dumps(ans, allow_nan=False))
            assert ans == integrate(paths[:size], H,T,gammas,297,draws=draws)
            values = [min(v[:size]) for v in direct_cost]
            for rec in ans['strata']:
                k = rec['k']
                exact = [x for e,x in enumerate(values) if e.bit_count()==k]
                truth = sum(exact)/len(exact)
                assert rec['lower'] <= truth <= rec['upper']
                assert rec['population'] == len(exact)
                if k <= 2:
                    assert rec['count'] == len(exact)
                if rec['exact']:
                    assert rec['mean'] == truth and rec['se'] == 0.
                    assert rec['cv_mean'] == truth and rec['cv_se'] == 0.
                else:
                    subset = list(_masks(n,k,draws,297))
                    assert len(subset) == len(set(subset)) == draws
                    assert all(e.bit_count() == k for e in subset)
                    sample = [values[e] for e in subset]
                    assert rec['mean'] == sum(sample)/draws
                    sem = math.sqrt(statistics.variance(sample)*(1-draws/len(exact))/draws)
                    assert math.isclose(rec['se'],sem,rel_tol=1e-12)
                    ref = rec['ref_path']
                    ref_sum = sum(row[ref] for i,row in enumerate(direct_cost) if i.bit_count()==k)
                    gaps = [direct_cost[e][ref]-values[e] for e in subset]
                    ref_mu = (ref_sum*draws-len(exact)*sum(gaps))/(draws*len(exact))
                    ref_se = math.sqrt(statistics.variance(gaps)*(1-draws/len(exact))/draws)
                    assert rec['cv_mean'] == ref_mu
                    assert math.isclose(rec['cv_se'],ref_se,rel_tol=1e-12)
                strata += 1
            for p,g in zip(ans['points'],gammas):
                probabilities = [g**i.bit_count()*(1-g)**(n-i.bit_count()) for i in range(1<<n)]
                truth = math.fsum(x*y for x,y in zip(values,probabilities))
                for i,v in enumerate(p['fixed_means']):
                    ref = math.fsum(x[i]*y for x,y in zip(direct_cost,probabilities))
                    assert math.isclose(v,ref,rel_tol=1e-13)
                assert p['lower'] <= truth*(1+1e-12)
                assert p['upper'] >= truth*(1-1e-12)
                if size==1 or draws >= (1<<n):
                    assert math.isclose(p['mean'],truth,rel_tol=1e-13)
                    assert p['se']==0 and p['exact_mass']==1
            tests += 1
    # Especially large combinatorial population, and near-complete strata.
    for k in (3, 41, 80):
        a = list(_masks(83,k,256,4244))
        assert len(set(a)) == len(a) == 256
        assert all(m.bit_count()==k and m < (1<<83) for m in a)
        assert a[:128] == list(_masks(83,k,128,4244))
    return dict(scenarios=tests, mask_configurations=masks, strata=strata,
                large_population_checks=3)


if __name__ == '__main__':
    print(json.dumps(check()))
