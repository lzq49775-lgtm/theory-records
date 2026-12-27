"""Exact reference for the half-marginal, finite-radius construction.

The sets encode rows by nonnegative integers and columns by negative ones.
All exponential local enumerations below are intended for small instances.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"核验"/"SecondReview"))
from peel import project, kernel, dot


def incidence(E, B):
    t = defaultdict(set)
    for i in B:
        for v in E[i]:
            t[v].add(i)
    return t


def components(adj):
    unseen = set(adj)
    while unseen:
        seed = min(unseen)
        todo = [seed]
        part = {seed}
        while todo:
            i = todo.pop()
            todo.extend(adj[i]-part)
            part.update(adj[i])
        unseen.difference_update(part)
        yield part


def ball(seed, radius, adj):
    new, out = {seed}, {seed}
    for _ in range(radius):
        new = set().union(*(adj[i] for i in new)) - out
        if not new:
            break
        out.update(new)
    return out


def eliminate(E, z, n, r, D, counts):
    """Classify once, and use only fixed small-degree links for propagation."""
    N0 = 3*n+r
    assert D >= 2 and N0 >= sum(y>0 for y in z)
    live = {i for i,y in enumerate(z) if D*y>=1}
    tiny = {i for i,y in enumerate(z) if 0<D*y<1}
    adj = [{j for j in live-{i} if E[j]&edge} for i,edge in enumerate(E)]
    batches = []
    counts["tiny"] += len(tiny)
    assert max(map(len,incidence(E,live).values()), default=0) <= D

    def move(stars):
        batch = {max(star, key=lambda i:(z[i],-i)) for star in stars}
        assert batch
        for i in batch:
            total = sum(z[k] for k in (adj[i]&live)|{i})
            assert total <= 2
            counts["at mass two"] += total == 2
        live.difference_update(batch)
        batches.append(batch)

    while True:
        t = incidence(E,live)
        assert len(live) <= len(t)+r
        lows = [s for s in t.values() if len(s)<=2]
        if len(lows)*D**2 <= N0:
            break
        move(lows)
    assert len(batches) <= 3*D**2
    high = {v for v in t if len(t[v])>=4}
    assert sum(len(t[v]) for v in high) <= F(8*N0,D*D)+12*r
    small = set(t)-high
    fixed = {i:set().union(*(t[v] for v in E[i]&small))-{i} for i in live}
    core, bad, seeds = [], set(), set()
    for part in components(fixed):
        if len(part)<=D:
            if any(E[i]&high for i in part):
                bad.update(part)
            else:
                core.append(part)
                assert all(not (adj[i]&live-part) for i in part)
        else:
            rest = set(part)
            while rest:
                i = min(rest)
                assert len(ball(i,D,fixed)) > D
                seeds.add(i)
                rest.difference_update(ball(i,2*D,fixed))
    assert D*len(seeds) <= N0
    assert len(bad) <= F(8*N0,D)+12*D*r
    live.difference_update(bad | seeds | set().union(*core))
    counts.update({"seeds":len(seeds),"small boundary":len(bad),"cores":len(core)})
    rounds = 0
    while live:
        t1 = incidence(E,live)
        move([star for v,star in t1.items() if v in small and len(star)<=2])
        rounds += 1
        assert rounds <= 4*D
    counts["waves"] += rounds
    counts["batches"] += len(batches)
    assert sum(z[i] for i in bad|seeds|tiny)<= F(30*n,D)+15*D*r
    order = []
    for batch in reversed(batches):
        classes = []
        for i in sorted(batch):
            optional = next((color for color in classes if color.isdisjoint(adj[i])),None)
            if optional is None:
                optional = set()
                classes.append(optional)
            optional.add(i)
        assert len(classes) <= 3*D
        order.extend(i for c in classes for i in sorted(c))
    assert set(order)|set().union(*core)|bad|seeds|tiny == {i for i,y in enumerate(z) if y}
    counts["marked"] += len(order)
    return core, order, adj


def law_core(E, target, group, adj, counts):
    """Split nonextreme points, insert at a low vertex, or six-color exactly."""
    def go(z, part):
        part = {i for i in part if z[i]}
        if not part:
            return {frozenset():F(1)}
        vertices = incidence(E,part)
        low = next((star for v,star in sorted(vertices.items()) if len(star)<3),None)
        out = defaultdict(F)
        if low:
            e = max(low,key=lambda i:(z[i],-i))
            assert sum(z[i] for i in (adj[e]&part)|{e}) <= 2
            half = go(z,part-{e})
            avail = sum(val for S,val in half.items() if not S&adj[e])
            assert avail >= z[e]/2
            q = z[e]/(2*avail)
            for S, val in half.items():
                mass = val*q if not S&adj[e] else 0
                out[S] += val-mass
                out[S|{e}] += mass
            counts["core low"] += 1
        elif all(3*z[i]==1 for i in part):
            # Direct finite search. Brooks' theorem guarantees success.
            colors = [set() for _ in range(6)]
            def paint(left):
                if not left:
                    return True
                i = max(left,key=lambda k:(sum(bool(c&adj[k]) for c in colors),-k))
                for c in colors:
                    if c&adj[i]:
                        continue
                    c.add(i)
                    if paint(left-{i}):
                        return True
                    c.remove(i)
                    if not c:
                        break
                return False
            if not paint(part):
                raise ArithmeticError("Failed to six-color a mixed regular component")
            for c in colors:
                out[frozenset(c)] += F(1,6)
            counts["core colors"] += 1
        else:
            loads = {v:sum(z[i] for i in s) for v,s in vertices.items()}
            rows = [tuple(int(v in e) for e in E) for v in vertices if loads[v]==1]
            vec = kernel(rows,sorted(part))
            assert vec
            def limit(sign):
                caps = [-z[i]/(sign*y) for i,y in vec.items() if sign*y<0]
                for v, s in vertices.items():
                    vdot = sign*sum(vec.get(i,0) for i in s)
                    if vdot>0:
                        caps.append((1-loads[v])/vdot)
                assert min(caps)>0
                return min(caps)
            a,b = limit(1),limit(-1)
            for u,p in ((a,b/(a+b)),(-b,a/(a+b))):
                y = [w+u*vec.get(i,0) for i,w in enumerate(z)]
                for S,val in go(y,part).items():
                    out[S] += p*val
            counts["core splits"] += 1
        return {S:p for S,p in out.items() if p}
    law = go(list(map(F,target)),group)
    assert sum(law.values())==1 and min(law.values())>0
    assert all(all(S.isdisjoint(adj[i]) for i in S) for S in law)
    for i in group:
        assert sum(y for S,y in law.items() if i in S)==target[i]/2
    return law


def events(E,z,core,order,adj,counts):
    """Store each positive event as a disjoint union of assignments."""
    law, read, event = {}, {}, {}
    for k, part in enumerate(core):
        var = -(k+1)
        law[var] = law_core(E,z,part,adj,counts)
        for i in sorted(part):
            read[i] = {var}
            event[i] = [((var,S),) for S in law[var] if i in S]
    for i in order:
        before = set(read) & adj[i]
        deps = sorted(set().union(*(read[j] for j in before)))
        prob = F(0)
        event[i] = []
        for tags in product(*(law[d] for d in deps)):
            state = dict(zip(deps,tags))
            if any(all(state[v]==bit for v,bit in case) for j in before for case in event[j]):
                continue
            prob += prod(law[v][b] for v,b in state.items())
            event[i].append(tuple(state.items())+((i,1),))
        assert prob>=z[i]/2>0
        prob = z[i]/(2*prob)
        law[i] = {1:prob,0:1-prob} if prob<1 else {1:prob}
        read[i] = set(deps)|{i}
        counts["coin certain"] += prob==1
    counts["events"] += sum(len(row) for row in event.values())
    assert all(sum(prod(law[v][s] for v,s in case) for case in event[i])==z[i]/2 for i in event)
    return law,read,event


def determinize(read, law, event, W, counts):
    r = len(W)
    users = {v:{e for e in read if v in read[e]} for v in law}
    # No two variables in a class affect the same output.
    batches, covered = [], []
    for v in sorted(law,key=lambda i:(-len(users[i]),i)):
        if len(law[v]) < 2:
            continue
        b = next((k for k, s in enumerate(covered) if not users[v]&s),len(batches))
        if b == len(batches):
            batches.append([])
            covered.append(set())
        covered[b].update(users[v])
        batches[b].append(v)

    def probability(i):
        return sum(prod(law[v].get(tag,0) for v,tag in case) for case in event[i])

    def sums():
        val = {i:probability(i) for i in event}
        return [sum(y*w[i] for i,y in val.items()) for w in W]

    start = sums()
    for batch in batches:
        # Probability transfers within one variable. Columns remain valid
        # during the entire color as every other influencing color is frozen.
        cols = {}
        while True:
            active = [v for v in batch if len(law[v])>=2][:r+1]
            if len(active)<=r:
                break
            pairs = []
            for v in active:
                a,b = list(law[v])[:2]
                if (v,a,b) not in cols:
                    old = law[v]
                    law[v] = {a:F(1)}
                    d = {i:probability(i) for i in users[v]}
                    law[v] = {b:F(1)}
                    for i in d:
                        d[i] -= probability(i)
                    law[v] = old
                    cols[v,a,b] = [sum(w[i]*y for i,y in d.items()) for w in W]
                pairs.append((v,a,b))
            vector = kernel(list(zip(*(cols[c] for c in pairs))),range(len(active)))
            assert vector
            action = [(pairs[i],d) for i,d in vector.items()]
            t = min(law[v][b if d>0 else a]/abs(d) for (v,a,b),d in action)
            assert t>0
            for (v,a,b),d in action:
                law[v][a] += t*d
                law[v][b] -= t*d
                assert sum(law[v].values())==1 and min(law[v].values())>=0
                law[v] = {s:y for s,y in law[v].items() if y}
            counts["color moves"] += 1
        assert start == sums()
    undecided = {v for v,p in law.items() if len(p)>1}
    assert len(undecided)<=len(batches)*r
    counts["unfixed"] += len(undecided)
    chosen = set()
    for i in event:
        if not read[i]&undecided:
            y = probability(i)
            assert y in (0,1)
            if y:
                chosen.add(i)
    for total,w in zip(start,W):
        assert total>=sum(w[i] for i in chosen)
    return chosen


def round_half(edges,x,weights,n,D,stats=None):
    """For selected integer D >= 2. n is an upper bound on #row vertices.

    weights is indexed first by edge then by statistic. Check the loss
    bound through the actual discarded mass, without expanding J^3.
    """
    if not edges:
        return set()
    stats = Counter() if stats is None else stats
    E = [set(e) for e in edges]
    W = [list(map(F,w)) for w in zip(*weights,strict=True)]
    x = list(map(F,x))
    assert len(x)==len(E)==len(weights) and W and min(map(min,W))>=0
    assert all(2<=len(e)<=3 and min(e)<0<=max(e) for e in E)
    assert 0<=min(x) and len({v for e in E for v in e if v>=0})<=n
    z = project(E,x,W,stats)
    r = len(W)
    core,order,adj = eliminate(E,z,n,r,D,stats)
    law,read,event = events(E,z,core,order,adj,stats)
    bound = max([1]+[len(v) for v in read.values()]+[sum(k in vs for vs in read.values()) for k in law])
    chosen = determinize(read,law,event,W,stats)
    assert all(not chosen&adj[i] for i in chosen)
    if bound>1:
        # An equivalent conservative comparison, stopping once the actual
        # number of dependencies is bounded.
        v = 1
        for _ in range(3*D*(3*D*D+4*D)+2):
            v *= 3*D
            if v >= bound:
                break
        assert v>=bound
    for w in W:
        diff = dot(w,x)/2-sum(w[i] for i in chosen)
        assert 0<=diff<=(F(30*n,D)+r*(15*D+bound**3))*max(w)
    stats["chosen"] += len(chosen)
    return chosen
