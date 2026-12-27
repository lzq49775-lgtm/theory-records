"""Exact finite checks for peeling to half marginals. Only Python 3.10+."""
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import prod
from random import Random
from peel_half import eliminate, events, round_half, law_core, incidence


def circulant(m):
    assert m%2==0
    v = [i//2 if i%2==0 else -1-i//2 for i in range(m)]
    return [{v[i],v[(i+1)%m],v[(i+2)%m]} for i in range(m)]


def review_events(z,adj,law,read,event,stats):
    """Replay full independent assignments. No probability formula for insertion used."""
    outcomes = Counter()
    for choice in product(*law.values()):
        assignment = dict(zip(law,choice))
        weight = prod(law[k][x] for k,x in assignment.items())
        matched = set().union(*(s for k,s in assignment.items() if k<0))
        for v,tag in assignment.items():
            if v>=0 and tag and matched.isdisjoint(adj[v]):
                matched.add(v)
        assert all(not adj[i]&matched for i in matched)
        for i in matched:
            outcomes[i] += weight
        for e,rows in event.items():
            y = sum(all(assignment[k]==s for k,s in case) for case in rows)
            assert y == int(e in matched)
        stats["full coin assignments"] += 1
    for e in read:
        assert outcomes[e] == z[e]/2
        stats["marginals"] += 1


def structures(stats):
    for m in (4,6,8,10):
        E = circulant(m)
        n = m//2
        for D in (3,4,m):
            z = [F(1,3)]*m
            core,order,adj = eliminate(E,z,n,2,D,stats)
            assert (len(core)==1 and not order) if D>=m else len(core)==0
            law,read,event = events(E,z,core,order,adj,stats)
            review_events(z,adj,law,read,event,stats)
        if m<=8:
            # Full-support nonextreme solutions require a split.
            for q in (F(1,4), F(2,7)):
                law = law_core(E,[q]*m,set(range(m)),adj,stats)
                for i in range(m):
                    assert sum(p for S,p in law.items() if i in S) == q/2
    # Force four small components incident to one high-degree vertex.
    core,order,_ = eliminate([{0,-i} for i in range(1,5)],[F(1,4)]*4,100,4,4,stats)
    assert not core and not order
    for m in (12,18,30,58,120,302):
        for D in (3,4,6,9):
            E = circulant(m)
            core, order, _ = eliminate(E,[F(1,3)]*m,m//2,1,D,stats)
            assert not core and 0<len(order)<m
            stats["large waves"] += 1

    # Core and inserted edges interact. Adding two leaf edges makes the
    # reduced graph feasible with a genuine nonintegral core distribution.
    base = circulant(4)
    E = base+[{0,-10},{10,-2}]
    z = [F(1,4)]*4 + [F(1,7)]*2
    core,order,adj = eliminate(E,z,3,1,8,stats)
    assert len(core)==1 and len(order)==2
    law,read,event = events(E,z,core,order,adj,stats)
    review_events(z,adj,law,read,event,stats)
    print("cores, seeds, layers and insertions",dict(stats),flush=True)


def algebra():
    for h in [2,16,1024,4096,8192,16384,32768,10**6]:
        inv = F(1,h)
        rho, k, p = 1+inv,h*h,(1-inv)/2
        xi = rho/(k*inv)
        a = 2*inv + 2*xi
        x = inv + (1+p)*(1+rho)*xi + (rho+1)*inv
        ratio = (3-2*p+(1-p)*a+x)/(2-p)
        assert (1+rho)*p < 1
        # Check the same intercept by intersecting the two affine bounds
        # for cost in (R + D_rep)/O, with Z = 0.
        t = (1-p+x-a)/(2-p)
        assert 1+t+a == 1+(1-p)*(1-t)+x == ratio
        if h==16384:
            assert ratio == F(288309545015476223,216177180160294912)
            assert ratio < F(1334,1000)
        print(h,ratio,format(float(ratio),".14f"))
    print("PASS. Intersection and fixed ratio, exact arithmetic.",flush=True)


def end_to_end(quick):
    rng = Random(227)
    stats = Counter()
    for k in range(40 if quick else 240):
        n = rng.randint(2,5)
        m = rng.randint(2,6)
        E = []
        for _ in range(rng.randint(3,9)):
            r,c = rng.choice(((1,2),(2,1),(1,1)))
            E.append(set(rng.sample(range(n),r)+rng.sample(range(-m,0),c)))
        stars = incidence(E,range(len(E)))
        x = [F(1,max(len(stars[v]) for v in e)) for e in E]
        weights = [(rng.randint(0,9), (k+i)%3, 1) for i in range(len(E))]
        S = round_half(E,x,weights,n,rng.randint(3,9),stats)
        for w in zip(*weights):
            assert sum(w[i] for i in S)<=sum(a*b for a,b in zip(w,x))/2
        stats["small hypergraphs"] += 1

    # Many independent components with exactly full-support targets.
    E = []
    for k in range(12 if quick else 36):
        shift = 20*k
        E.extend({v+shift if v>=0 else v-shift for v in e} for e in circulant(8))
    S = round_half(E,[F(1,3)]*len(E),[(1, i%3) for i in range(len(E))],len(E)//2,8,stats)
    assert S and len(S)<=len(E)//6
    stats["final core matching"] = len(S)
    # The displayed edge sees a total of exactly 2 at removal.
    E = [{0,-1,-2},{0,-3},{1,-1},{2,-2}]
    core,order,adj = eliminate(E,[F(1,2)]*4,3,1,4,stats)
    assert not core and len(order)==4 and stats["at mass two"]
    law,read,event = events(E,[F(1,2)]*4,core,order,adj,stats)
    review_events([F(1,2)]*4,adj,law,read,event,stats)
    assert stats["color moves"] and stats["tiny"]
    print("full rounding",dict(stats))
    print("PASS. Half marginals, simultaneous moments and disjointness.")


if __name__ == "__main__":
    import sys
    algebra()
    structures(Counter())
    end_to_end("--quick" in sys.argv)
