"""Checks for the exact-prefix, shift, and small-parameter star solvers.

All totals used in the optimum oracle are integers. Test thresholds selected
by hand exercise the rest of the code. Those tests do not assert the ratio
for parameter combinations not covered by the theorem.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations,groupby,product
from random import Random
import sys
from thirds import (factor,choose,positions,layers,partitions,cuts,solve,cost,
                    exact_prefix,initial,star_solutions,constants)
from star_block import block,generate,threshold,place,pack


def oracle(a,b,f):
    """Dynamic programming over integer row allocations, no forest recursion."""
    @lru_cache(None)
    def visit(i,rem):
        if i==len(a):
            return 0
        return min(f[i]*sum(t>0 for t in row) +
                   visit(i+1,tuple(y-t for y,t in zip(rem,row)))
                   for row in product(*(range(min(a[i],y)+1) for y in rem))
                   if sum(row)==a[i])
    return visit(0,tuple(b))


def composition(rng,total,n):
    cuts = [0]+sorted(rng.sample(range(1,total),n-1))+[total]
    return tuple(t-s for s,t in zip(cuts,cuts[1:]))


def verify(a,b,f,val,X):
    assert tuple(map(sum,X))==a and tuple(map(sum,zip(*X)))==b
    assert all(v>=0 for row in X for v in row)
    assert val==cost(f,X)


def main(quick):
    rng = Random(23877)
    counts = Counter()
    assert choose("1/1500")==16384 and factor(16384)==F(288309545015476223,216177180160294912)
    assert factor(16384)<F(1334,1000)
    for H in (2,3,4,7,100,16384):
        assert constants(H,F(10**19)) is None
    for rep in range(80 if quick else 1500):
        K = rng.randrange(1,23)
        rho = 1+F(1,rng.randint(1,7))
        fees = sorted((F(rng.randrange(1,10))*rho**rng.randint(0,33)
                       for i in range(rng.randrange(1,14))),reverse=True)
        h,u = layers(fees,rho)
        assert all(f<=u[t]<=rho*f for f,t in zip(fees,h))
        pos = positions(u,rho,K)
        assert all(t-s==max(j for j in range(1,K+1) if rho**j*y<=x)
                   for s,t,x,y in zip(pos,pos[1:],u,u[1:]))
        tau = F(1,rng.randint(1,9))
        G = rng.choice(u)*rho**rng.randrange(K)/tau
        paths = {sum(v>=tau*G/rho**j for v in u) for j in range(K)}
        assert paths==set(cuts(u,rho,K,tau,G))
        for t in paths:
            layouts = set(partitions(h,pos,K,t))
            other = set()
            for shift in range(K):
                low = [i for i,x in enumerate(h) if x>=t]
                other.add(tuple(tuple(k) for _,k in groupby(low,key=lambda i:(pos[h[i]]-shift)//K)))
            assert other==layouts
            for groups in layouts:
                for ids in groups:
                    assert len(ids)*u[h[ids[0]]]<=rho**(2*K)*sum(fees[i] for i in ids)
            counts["explicit shifts"] += K
            counts["distinct pairs"] += len(other)
    for rep in range(90 if quick else 1340):
        total = rng.randint(4,10)
        n,m = rng.randrange(1,4),rng.randrange(1,5)
        a,b = composition(rng,total,n),composition(rng,total,m)
        f = tuple(rng.randrange(6) for _ in a)
        optimum = oracle(a,b,f)
        units,rate = F(7,11),F(3,19)
        ra,rb,rf = (tuple(v*x for v in seq) for seq,x in ((a,units),(b,units),(f,rate)))
        val,X = solve(ra,rb,rf,H=rng.choice([3,32,16384]),stats=counts)
        verify(ra,rb,rf,val,X)
        assert val==optimum*rate
        counts["zero fee rows"] += f.count(0)
        ids = sorted(range(n),key=lambda i:-f[i])
        a,f = tuple(a[i] for i in ids),tuple(f[i] for i in ids)
        G = initial(a,b,f)[0]
        for k in range(1,sum(y>0 for y in f)+1):
            Y = exact_prefix(a[:k],b,f[:k],G)
            assert cost(f[:k],Y)==oracle(a[:k],b,f[:k])
            counts["partial or full prefixes"] += 1
            counts["subset searches"] += int(G//f[k-1]<m)
    print("Exact and combinatorial checks",dict(sorted(counts.items())),flush=True)
    # A two-row, one-column reservation may expire in its second row's tier.
    E = list(generate([2,1],[4],[0,1],[5,2]))
    assert any(e.rows==(0,1) and e.profit==3 and e.k==(1,0) for e in E)
    # Independently force a positive tilt with affordable test parameters.
    # At A=1, the first three large columns are enough even after charging 2.
    # With more than q+2 large columns at zero, the minimizer is positive.
    W,tilt = threshold([1],[1,1,1,1,1],[0],[1],[],[],1)
    assert tilt==[1] and not W
    counts = Counter()
    for rep in range(10 if quick else 92):
        total = rng.randint(4,10)
        n,m = rng.randrange(2,5),rng.randrange(1,4)
        a,b = composition(rng,total,n),composition(rng,total,m)
        f = tuple(sorted([rng.choice((1,2,7,14)) for i in range(n-1)] + [rng.choice((0,1,2))],
                         reverse=True))
        a,b,f = [tuple(map(F,t)) for t in (a,b,f)]
        G,X0 = initial(a,b,f)
        optimum = oracle(tuple(map(int,a)),tuple(map(int,b)),f)
        for tau in (F(1,2),F(7,4)):
            for val,X in star_solutions(a,b,f,G,2,4,tau,counts):
                verify(a,b,f,val,X)
                assert val>=optimum
                counts["layouts optimal"] += val==optimum
    assert counts["low blocks"]>0 and counts["packing updates"]>0
    print("Reduced test parameters only",dict(sorted(counts.items())))
    # Same-tier, pairwise disjoint positive LP solution. One case exercises
    # the actual selection and placement, including a nonempty matching.
    control = Counter()
    a = [F(1)]*8
    value,X = block(a,a,a,[0]*8,[F(1)],8,16,control)
    verify(tuple(a),tuple(a),a,value,X)
    assert value==8 and control["chosen"]>0 and control["color moves"]>0
    print("End-to-end block with retained stars",dict(sorted(control.items())))
    for a,b,f in [([],[],[]),([1],[2],[7]),([1],[1],[-1]),([1,2],[3],[1])]:
        try:
            solve(a,b,f)
        except ValueError:
            pass
        else:
            raise AssertionError("Should not accept malformed inputs")
    print("OK")


if __name__=="__main__":
    main("--quick" in sys.argv)
