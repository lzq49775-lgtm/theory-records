"""Rational implementation of simultaneous rank-three rounding, for small tests.

The two-level rule uses a deterministic ID tie break. Its true marginal is
computed exactly before thinning. Small alphabets and unpadded neighborhoods
are tried first, but used only if every marginal reaches the required rate.
The fallback proof uses the collision bound in the note. No random sampling.
"""
from fractions import Fraction as F
from collections import defaultdict
from math import floor, ceil, prod, lcm
from bounds import coefficients


def direction(columns):
    """Return a nonzero integral dependence, or None for independent columns."""
    pivots = {}
    n = len(columns)
    for j, col in enumerate(columns):
        v, h = list(map(F, col)), [int(i == j) for i in range(n)]
        for k in range(len(col)):
            if not v[k]:
                continue
            if k not in pivots:
                pivots[k] = v, h
                break
            base, how = pivots[k]
            u = v[k]/base[k]
            v = [x-u*y for x, y in zip(v, base)]
            h = [x-u*y for x, y in zip(h, how)]
        else:
            den = lcm(*(y.denominator for y in h))
            return [int(den*y) for y in h]
    return None


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def aggregate(weights, x):
    return tuple(dot(w, x) for w in zip(*weights))


def copies(edges, x, weights, H, stats):
    """Remove all but at most 2r fractional multiplicities, then round down."""
    r = len(weights[0])
    z = [H*F(v) for v in x]
    initial = aggregate(weights, z)
    while True:
        active = [i for i, val in enumerate(z) if val.denominator != 1]
        if len(active) <= 2*r:
            break
        by_vertex = defaultdict(int)
        for i in active:
            for v in edges[i]:
                by_vertex[v] += 1
        large = [v for v in by_vertex if by_vertex[v] >= 7]
        cols = [tuple(weights[i])+tuple(int(v in edges[i]) for v in large) for i in active]
        assert len(cols) > len(cols[0])
        step = direction(cols)
        assert step and any(step)
        t = min(F((ceil(z[i]) if d > 0 else floor(z[i])) - z[i], d)
                for i, d in zip(active, step) if d)
        assert t > 0
        for i, d in zip(active, step):
            z[i] += t*d
        stats["sparsity moves"] = stats.get("sparsity moves", 0)+1
    assert aggregate(weights, z) == initial
    return [i for i, val in enumerate(z) for _ in range(floor(val))]


def graph(edges, origin, D, pad):
    """Closed neighborhoods for real copies. Private dummies have no output."""
    n = len(origin)
    occ = defaultdict(set)
    for i, src in enumerate(origin):
        for v in edges[src]:
            occ[v].add(i)
    assert not occ or max(map(len, occ.values())) <= D//3
    k = n
    groups = []
    for i, src in enumerate(origin):
        here = set().union(*(occ[v] for v in edges[src]))
        assert i in here and len(here) <= D
        if pad:
            extra = D-len(here)
            here.update(range(k, k+extra))
            k += extra
        groups.append(frozenset(here))
    return tuple(groups), k


def before(dist, idx, pivot, target):
    return sum(p for label, p in dist[idx].items() if (label, idx) < (pivot, target))


def enough_smaller(outside, dist, pivot, target):
    """Probability of at least two earlier outsiders, using the 0/1 count."""
    none, once = F(1), F(0)
    for k in outside:
        p = before(dist, k, pivot, target)
        once, none = once*(1-p)+none*p, none*(1-p)
    return 1-none-once


def marginal(e, groups, dist, two):
    """Exact eligibility before thinning, for independent, nonuniform labels."""
    around = groups[e]
    other = sorted(around-{e})
    answer = F(0)
    for tag, p in dist[e].items():
        later = {g: 1-before(dist, g, tag, e) for g in other}
        answer += p*prod(later.values())
        if two:
            for g in other:
                if later[g] == 1:
                    continue
                if g >= len(groups):
                    earlier = 1-later[g]
                else:
                    outside = groups[g]-around
                    if len(outside) < 2:
                        continue
                    earlier = sum(a*enough_smaller(outside, dist, v, g)
                                  for v, a in dist[g].items() if (v, g) < (tag, e))
                answer += p*earlier*prod(w for h, w in later.items() if h != g)
    assert 0 <= answer <= 1
    return answer


def support(e, groups, two):
    a = set(groups[e])
    if two:
        for g in groups[e]:
            if g < len(groups):
                a.update(groups[g])
    return a


def distributions(edges, origin, D, q, two):
    """Find the first verified finite label domain and exact thinning coins."""
    cap = D**(6 if two else 2)
    for pad in [False, True]:
        groups, num = graph(edges, origin, D, pad)
        size = 2
        while True:
            uniform = {i:F(1,size) for i in range(size)}
            law = [uniform]*num
            raw = [marginal(i, groups, law, two) for i in range(len(groups))]
            if min(raw) >= q:
                for val in raw:
                    coin = q/val
                    law.append({1:coin, 0:1-coin} if coin < 1 else {1:F(1)})
                return groups, num, law, size, pad
            if size == cap or (not pad and size >= min(8,cap)):
                break
            size = min(cap, 2*size)
    raise ArithmeticError("The proven finite alphabet must suffice.")


def stabilize(groups, num, law, weights, two, stats):
    """Move distributions of a color while preserving all moments exactly."""
    r = len(weights[0])
    watch = [support(e, groups, two)|{num+e} for e in range(len(groups))]
    affects = [[] for _ in law]
    for e, vs in enumerate(watch):
        for v in sorted(vs):
            affects[v].append(e)
    order = sorted(range(len(law)), key=lambda v: (-len(affects[v]), v))
    colors = []
    touched = []
    for v in order:
        if len(law[v]) == 1:
            continue
        idx = next((i for i, out in enumerate(touched) if out.isdisjoint(affects[v])), len(touched))
        if idx == len(touched):
            colors.append([])
            touched.append(set())
        colors[idx].append(v)
        touched[idx].update(affects[v])
    stats["colors"] = len(colors)

    def chance(e):
        return law[num+e].get(1, F(0))*marginal(e, groups, law, two)

    def expectation():
        return aggregate(weights, [chance(e) for e in range(len(groups))])

    def column(v, label):
        old = law[v]
        law[v] = {label:F(1)}
        y = [F(0)]*r
        for e in affects[v]:
            u = chance(e)
            y = [a + u*w for a, w in zip(y, weights[e])]
        law[v] = old
        return y

    initial = expectation()
    for batch in colors:
        cache = {}
        while True:
            active = [v for v in batch if len(law[v]) > 1][:r+1]
            if len(active) <= r:
                break
            pairs, cols = [], []
            for v in active:
                i,j = list(law[v])[:2]
                pairs.append((v, i, j))
                for tag in (i,j):
                    if (v,tag) not in cache:
                        cache[v,tag] = column(v,tag)
                cols.append([a-b for a,b in zip(cache[v,i],cache[v,j])])
            step = direction(cols)
            assert step and any(step)
            t = min(law[v][j if d>0 else i]/abs(d)
                    for (v,i,j), d in zip(pairs,step) if d)
            assert t > 0
            for (v,i,j), d in zip(pairs,step):
                law[v] = law[v].copy()
                law[v][i] += t*d
                law[v][j] -= t*d
                assert min(law[v].values()) >= 0 and sum(law[v].values()) == 1
                law[v] = {k:p for k,p in law[v].items() if p}
            stats["color moves"] = stats.get("color moves",0)+1
        assert initial == expectation()
    left = {v for v, dist in enumerate(law) if len(dist)>1}
    assert len(left) <= r*len(colors)
    selected = []
    for e, vs in enumerate(watch):
        if not left.isdisjoint(vs):
            continue
        x = chance(e)
        assert x in (0, 1)
        if x:
            selected.append(e)
    stats["undecided tags"] = len(left)
    return selected


def round_edges(edges, x, weights, H, two=True, stats=None):
    """Return indices of a matching. The input incidence vector x is feasible.

    weights[e] contains nonnegative rational statistics for edge e.
    """
    params = coefficients(H, two)
    if stats is None:
        stats = {}
    if not edges:
        return []
    edges = [frozenset(e) for e in edges]
    x = [F(y) for y in x]
    weights = [tuple(map(F, w)) for w in weights]
    assert len(x) == len(edges) == len(weights)
    r = len(weights[0])
    assert r > 0 and min(x) >= 0 and all(1<=len(e)<=3 for e in edges)
    assert all(len(w)==r and min(w)>=0 for w in weights)
    used = defaultdict(F)
    for e, y in zip(edges, x):
        for v in e:
            used[v] += y
    assert max(used.values()) <= 1
    origin = copies(edges, x, weights, H, stats)
    stats["copies"] = len(origin)
    S = []
    if origin:
        groups, num, law, size, pad = distributions(edges, origin, params["D"], params["q"], two)
        stats["padded"] = pad
        stats["alphabet"] = size
        picked = stabilize(groups, num, law, [weights[i] for i in origin], two, stats)
        S = [origin[i] for i in picked]
    assert sum(len(edges[i]) for i in S) == len(set().union(*(edges[i] for i in S)))
    stats["selected"] = len(S)
    j = params["D"]**2+1 if two else params["D"]
    assert stats.get("colors",0) <= j**2
    for w in zip(*weights):
        loss = params["p"]*dot(w, x) - sum(w[i] for i in S)
        assert 0 <= loss <= (2+j**3)*r*max(w)
    return S
