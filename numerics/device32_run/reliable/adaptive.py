"""Adaptive selection among unsliced shared trees, conditional on a local mask.

Costs and conditional sums are Python integers. For each erased count K, all
masks of size K have equal probability. We enumerate K <= 2 and small strata
and sample other strata independently without replacement. The same sample
is reweighted for all gammas. Standard errors quantify mask sampling only.

We also integrate each single path exactly and bound the adaptive mean even
for unobserved masks, conditional on this fixed library of trees. Neither
bound constrains a different contraction optimizer.

An additional control-variate diagnostic subtracts the sample mean saving
from the exact conditional mean of a reference tree chosen before sampling.
It has no sampling error when the same tree wins every mask. It can be
noisier otherwise. Do not pick between estimators by their observed means.
"""
from __future__ import annotations

import itertools
import math
import random
from collections import defaultdict
from functools import lru_cache


@lru_cache(maxsize=256)
def _history_weights(H, a):
    # [x^h] (1+2x)^a (1+x)^(H-a) sums 2^|erased & S| over histories
    # with h erasures when |S| = a.
    return tuple(sum((math.comb(a, j) << j) * math.comb(H-a, h-j)
                     for j in range(max(0, h-H+a), min(h, a)+1))
                 for h in range(H+1))


def _visits(mask, T):
    # Indexed by *retained* targets. Sum visits by erased target count.
    totals = [0]*(T+1)
    values = [0]*(1 << T)
    for kept in range(1, 1 << T):
        v = 2*(mask & kept).bit_count() + int(not (mask & (kept & -kept)))
        values[kept] = v
        totals[T - kept.bit_count()] += v
    return values, totals


def _compile(terms, H, T, visits):
    # Group a_i 2^|S_i & history_erased| in each target support class.
    coeff = defaultdict(int)
    for m, k, mask, across, inner in terms:
        m, k, mask, across, inner = map(int, (m, k, mask, across, inner))
        if (min(m, k) <= 0 or mask >> T or (across | inner) >> H
                or across & inner):
            raise ValueError('invalid term dimensions or bitsets')
        coeff[mask, across | inner] += 8*m*k
        coeff[mask, across] -= 2*m
    if not coeff:
        raise ValueError('empty contraction tree')

    by_size = defaultdict(lambda: [0]*(T+1))
    by_hist = defaultdict(list)
    no_hist = defaultdict(int)
    for (mask, hist), c in coeff.items():
        if not c:
            continue
        if mask not in visits:
            visits[mask] = _visits(mask, T)
        lookup, by_q = visits[mask]
        by_hist[hist].append((c, lookup))
        no_hist[mask] += c
        sums = by_size[hist.bit_count()]
        for q, v in enumerate(by_q):
            sums[q] += c*v

    # Total (not average) FLOPs of the tree for every K. History and target
    # counts combine by polynomial multiplication. No floating cancellation.
    fixed = [0]*(H+T+1)
    for size, sums in by_size.items():
        hist_w = _history_weights(H, size)
        for q, value in enumerate(sums):
            if value:
                for h, v in enumerate(hist_w):
                    fixed[h+q] += value*v
    base = [0]*(1 << T)
    for mask, c in no_hist.items():
        for i, v in enumerate(visits[mask][0]):
            base[i] += c*v
    assert base[0] == 0 and base[-1] == fixed[0] and min(fixed) >= 0

    # For any fixed target pattern, only the crossing / inner history bits
    # can affect the numbers of contractions. Cache coefficients per pattern.
    lut = [None]*(1 << T)
    grouped = list(by_hist.items())

    def cost(history, kept):
        if not kept or not history:
            return base[kept]
        items = lut[kept]
        if items is None:
            items = []
            for hist, cs in grouped:
                factor = sum(c * vs[kept] for c, vs in cs)
                if factor:
                    items.append((hist, factor))
            lut[kept] = items
        total = 0
        for subset, c in items:
            total += c << (history & subset).bit_count()
        return total

    return cost, fixed, base


def _masks(n, k, count, seed):
    population = math.comb(n, k)
    if count == population:
        for erased in itertools.combinations(range(n), k):
            yield sum(1 << i for i in erased)
        return
    # Sampling combinations directly handles populations larger than sys.maxsize.
    # Duplicates are discarded. The sample has a prefix-stable order for
    # repeat runs with a larger budget until the stratum becomes exhaustive.
    rng = random.Random(f'row-adaptive-v1/{seed}/{k}')
    seen = set()
    invert = (1 << n)-1 if k > n-k else 0
    while len(seen) < count:
        x = invert ^ sum(1 << i for i in rng.sample(range(n), min(k, n-k)))
        if x not in seen:
            seen.add(x)
            yield x


def integrate(paths, H, T, gammas, seed, draws=256):
    """Integrate path minimum with stratified SE and deterministic bounds.

    Rows in points follow gammas. The independent randomization seed should
    be unique per row/window, reused only for deliberately paired estimates.
    exact_mass is the probability of strata integrated exactly, not the
    fraction of sampled masks. The reported raw estimator is never clipped.
    """
    H, T, seed, draws = map(int, (H, T, seed, draws))
    gammas = [float(g) for g in gammas]
    if min(H, T) < 0 or T > 16 or draws < 2 or any(not 0 <= g <= 1 for g in gammas):
        raise ValueError('invalid H, T, sample budget or replacement probability')
    n = H+T
    visits = {}
    trees = [_compile(path, H, T, visits) for path in paths]
    if not trees:
        raise ValueError('no candidate paths')
    functions, fixed, base = zip(*trees)
    baseline = [min(v) for v in zip(*base)]
    # Erasing history variables only increases dimensions. Thus for each
    # retained target set a lower bound is its cost at zero history erasures.
    low_by_q = [0]*(T+1)
    for kept, v in enumerate(baseline):
        low_by_q[T-kept.bit_count()] += v
    strata = []
    target_all = (1 << T) - 1
    hist_all = (1 << H) - 1
    for k in range(n+1):
        pop = math.comb(n, k)
        lower = sum(low_by_q[q]*math.comb(H,k-q)
                    for q in range(max(0,k-H), min(k,T)+1))
        totals = [v[k] for v in fixed]
        upper = min(totals)
        ref = totals.index(upper)
        analytic = k > 2 and (len(trees) == 1 or lower == upper)
        if analytic:
            method, count = 'analytic', 0
            mean = lower_bound = upper_bound = upper / pop
            se = 0.
            cv_mean, cv_se = mean, se
        else:
            count = pop if k <= 2 else min(pop, draws)
            method = 'enumerated' if count == pop else 'sampled'
            sums = [0]*len(trees)
            s = ss = save = save_sq = 0
            for bits in _masks(n, k, count, seed):
                history, kept = bits & hist_all, target_all ^ (bits >> H)
                values = [f(history, kept) for f in functions]
                best = min(values)
                s += best
                ss += best*best
                gap = values[ref] - best
                save += gap
                save_sq += gap*gap
                lower += best - baseline[kept]
                for i, v in enumerate(values):
                    sums[i] += v
            # For each unobserved mask, one could always choose any
            # particular fixed path, conditional on K.
            upper = s + min(v-u for v, u in zip(totals, sums))
            assert 0 <= lower <= upper <= min(totals)
            if count == pop:
                assert lower == upper == s and sums == totals
            mean = s/count
            lower_bound, upper_bound = lower/pop, upper/pop
            # Exact sum of squares, unbiased sample variance, FPC.
            se = math.sqrt((pop-count)*(count*ss-s*s)/(pop*count*count*(count-1))) if count > 1 else 0.
            cv_mean = (totals[ref]*count - pop*save)/(pop*count)
            cv_se = math.sqrt((pop-count)*(count*save_sq-save*save)/(pop*count*count*(count-1))) if count > 1 else 0.
        strata.append(dict(k=k, population=pop, count=count, method=method,
                           exact=(method != 'sampled'), mean=mean, se=se,
                           cv_mean=cv_mean, cv_se=cv_se, ref_path=ref,
                           lower=lower_bound, upper=upper_bound))

    points = []
    for g in gammas:
        weights = [g**k * (1-g)**(n-k) for k in range(n+1)]
        binom = [w*r['population'] for w,r in zip(weights,strata)]
        mass = math.fsum(binom)
        assert abs(mass - 1.) < 1e-12
        def weighted(name):
            return math.fsum(w*r[name] for w,r in zip(binom,strata)) / mass
        fixed_means = [math.fsum(w*v for w,v in zip(weights,counts))/mass for counts in fixed]
        mu, low, high = map(weighted, ('mean','lower','upper'))
        se = math.hypot(*(w*r['se'] for w,r in zip(binom,strata))) / mass
        cv_mu = weighted('cv_mean')
        cv_se = math.hypot(*(w*r['cv_se'] for w,r in zip(binom,strata))) / mass
        full = math.fsum(w for w,r in zip(binom,strata) if r['exact']) / mass
        assert low <= high*(1+1e-12) and high <= min(fixed_means)*(1+1e-12)
        points.append(dict(gamma=g,mean=mu,se=se,rse=se/mu if mu else 0.,exact_mass=full,
                           cv_mean=cv_mu,cv_se=cv_se,
                           cv_outside_bounds=bool(cv_mu < low*(1-1e-12) or cv_mu > high*(1+1e-12)),
                           lower=low,upper=high,fixed_means=fixed_means,fixed_upper=min(fixed_means),
                           outside_bounds=bool(mu < low*(1-1e-12) or mu > high*(1+1e-12))))
    return dict(points=points,strata=strata,seed=seed,H=H,T=T,draws=draws,paths=len(trees))
