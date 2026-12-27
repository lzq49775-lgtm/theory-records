"""Finite tests for local rounding, including nonuniform conditional laws."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod
from random import Random
from priority import graph, marginal, round_edges, direction, dot
from bounds import coefficients
import sys


def eligible(e, groups, order, two):
    label = lambda j: (order[j], j)
    earlier = [j for j in groups[e] if label(j) < label(e)]
    if not earlier:
        return True, 1
    if not two or len(earlier) > 1:
        return False, 0
    g, = earlier
    if g >= len(groups):
        return True, 2
    ok = sum(label(j)<label(g) for j in groups[g]) >= 2
    return ok, 3 if ok else 0


def labels(quick):
    rng = Random(627)
    c = Counter()
    for _ in range(8 if quick else 64):
        n = rng.randint(3,6)
        edges = [frozenset(rng.sample(range(9),rng.randint(1,3))) for i in range(n)]
        groups, num = graph(edges, range(n), 3*n, False)
        groups = list(groups)
        for i in rng.sample(range(n),2):
            groups[i] = groups[i]|{num}
            num += 1
        dist = []
        for i in range(num):
            p = F(rng.randint(1,8),9)
            dist.append({0:1-p,1:p})
        for two in (False,True):
            target = [marginal(i, groups, dist, two) for i in range(n)]
            accum = [F(0)]*n
            for order in product((0,1),repeat=num):
                prob = prod(d[i] for d,i in zip(dist,order))
                used = set()
                for i in range(n):
                    accept, kind = eligible(i, groups, order, two)
                    if accept:
                        assert used.isdisjoint(edges[i])
                        used.update(edges[i])
                        accum[i] += prob
                        c["accepted rank "+str(kind)] += 1
                c["labelings"] += 1
            assert target == accum
            c["marginals"] += n
    if not quick:
        assert c["accepted rank 3"]
    print("exact label tests, 2=private first, 3=blocked real first",dict(c), flush=True)


def nullspaces():
    rng = Random(55)
    for n in range(1,12):
        for m in (1,4,9,17):
            cols = [[F(rng.randint(-20,20),rng.randint(1,5)) for i in range(n)] for j in range(m)]
            d = direction(cols)
            assert d or m <= n
            if d:
                assert all(dot(row,d)==0 for row in zip(*cols)) and any(d)
    print("44 rectangular systems checked", flush=True)


def matchings(quick):
    totals = Counter()
    for two in (False, True):
        for m in ([11,24] if quick else [11,24,48,72]):
            # Each center belongs to nine interdependent fractional columns.
            es = [(10*i,10*i+1+j) for i in range(m) for j in range(9)]
            w = [(1, F(1+(j%3),3)) for j in range(len(es))]
            x = [F(1,9)]*len(es)
            stats = {}
            S = round_edges(es,x,w,3,two,stats)
            assert len({k//9 for k in S}) == len(S)
            assert len(S) <= coefficients(3,two)["p"]*m
            totals.update(stats)
            print("round",two,m,stats,flush=True)
        n = 45 if quick else 125
        es = [(i, i+n, i+2*n) for i in range(n)]
        stats = {}
        S = round_edges(es,[1]*n,[(1,)]*n,2,two,stats)
        assert S and len(S) <= n*coefficients(2,two)["p"]
        totals.update(stats)
        print("independent copies",two,n,"chosen",len(S),flush=True)
    assert totals["color moves"] and totals["selected"] and totals["sparsity moves"]
    print("PASS. Exact moments, coloring, sparsification and matchings.",flush=True)


if __name__ == "__main__":
    quick = "--quick" in sys.argv
    nullspaces()
    labels(quick)
    matchings(quick)
