"""Small rational implementation and checks of Peeling.md. Standard library only.
No LP solver, no imports from project files. Use without -O.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod
from random import Random


def dot(w, x):
    return sum((a*b for a, b in zip(w, x, strict=True)), Q())


def kernel(rows, free):
    # Exact row operations, then clear denominators of one null vector.
    cols = list(free)
    a = [[Q(row[j]) for j in cols] for row in rows]
    piv = []
    for k in range(len(cols)):
        i = len(piv)
        t = next((u for u in range(i,len(a)) if a[u][k]), None)
        if t is None:
            continue
        a[t], a[i] = a[i], a[t]
        a[i] = [y/a[i][k] for y in a[i]]
        for j in range(len(a)):
            if j!=i and a[j][k]:
                a[j] = [y-a[j][k]*u for y,u in zip(a[j],a[i])]
        piv.append(k)
    if len(cols)==len(piv):
        return None
    v = next(k for k in range(len(cols)) if k not in piv)
    d = [Q()]*len(cols)
    d[v] = Q(1)
    for i,k in enumerate(piv):
        d[k] = -a[i][v]
    b = lcm(*(y.denominator for y in d))
    ans = {i:int(b*u) for i,u in zip(cols,d) if u}
    assert ans and all(sum(w[i]*y for i,y in ans.items())==0 for w in rows)
    return ans


def project(E,x,W,stats):
    z = list(x)
    vertices = sorted(set.union(*E))
    incidence = [tuple(int(v in e) for e in E) for v in vertices]
    while True:
        active = [i for i,v in enumerate(z) if v]
        load = [dot(row,z) for row in incidence]
        assert max(load)<=1 and min(z)>=0
        tight = [row for row,y in zip(incidence,load) if y==1]
        d = kernel(W+tight,active)
        if d is None:
            assert len(active)<=len(tight)+len(W)
            assert len(active)<=3*sum(z)+len(W)
            assert all(dot(row,x)==dot(row,z) for row in W)
            return z
        limits = [-z[j]/u for j,u in d.items() if u<0]
        for row,y in zip(incidence,load):
            v = sum(row[j]*u for j,u in d.items())
            if v>0:
                limits.append((1-y)/v)
        step = min(limits)
        assert step>0
        for j,u in d.items():
            z[j] += step*u
        stats["projection_steps"] += 1


def peel(E,z,r,l,stats):
    D = 2**l
    B = {e for e,y in enumerate(z) if y>=Q(1,D)}
    stats["tiny"] += sum(0<y<Q(1,D) for y in z)
    adj = [{j for j in B-{i} if E[i]&E[j]} for i in range(len(E))]
    n0 = len(B)
    batches = []
    for _ in range(12*l):
        N = len(B)
        if not N:
            break
        V = set().union(*(E[i] for i in B))
        assert N<=len(V)+r
        batch = set()
        for v in V:
            incident = [i for i in B if v in E[i]]
            assert len(incident)<=D
            if len(incident)<=3:
                batch.add(max(incident,key=lambda e:(z[e],-e)))
        assert 12*len(batch)>=N-4*r
        if not batch:
            break
        for e in batch:
            closed = z[e]+sum(z[f] for f in adj[e]&B)
            assert closed<=Q(7,3)
            stats["marked"] += 1
            stats["tight_7_3"] += int(closed==Q(7,3))
        B -= batch
        batches.append(batch)
    stats["residual"] += len(B)
    assert len(B)<=Q(n0,D)+4*r
    order = []
    for batch in reversed(batches):
        colors = []
        for e in sorted(batch):
            target = next((c for c in colors if not c&adj[e]),None)
            if target is None:
                target = set()
                colors.append(target)
            target.add(e)
        assert len(colors)<=3*D
        for color in colors:
            order.extend(sorted(color))
    stats["batches"] += len(batches)
    assert len(order)==n0-len(B)
    assert sum(z[e] for e in set(range(len(E)))-set(order))<=6*sum(z)/D+5*r
    return order,adj


def coin_tables(order,adj,z,stats):
    previous = {}
    watch = {}
    full = {}
    rates = {}
    for e in order:
        previous[e] = set(rates)&adj[e]
        prior = set().union(*(watch[f] for f in previous[e]))
        watch[e] = prior|{e}
        variables = [j for j in order if j in prior]
        available = Q()
        full[e] = []
        for bits in product([0,1],repeat=len(variables)):
            win = set()
            weight = Q(1)
            for i,bit in zip(variables,bits):
                weight *= rates[i] if bit else 1-rates[i]
                if bit and not win&adj[i]:
                    win.add(i)
            if win&adj[e]:
                continue
            available += weight
            full[e].append(list(zip(variables,bits))+[(e,1)])
        assert available>=Q(3,7)*z[e]>0
        rates[e] = Q(3,7)*z[e]/available
        assert 0<rates[e]<=1
        stats["coin_sites"] += 1
        stats["certain"] += int(rates[e]==1)
    def marginal(e):
        return sum(prod(rates[i] if bit else 1-rates[i] for i,bit in line)
                   for line in full[e])
    for e in order:
        assert marginal(e)==Q(3,7)*z[e]
    if len(order)<=9:
        probs = Counter()
        for bits in product([0,1],repeat=len(order)):
            weight = Q(1)
            win = set()
            for i, bit in zip(order,bits):
                weight *= rates[i] if bit else 1-rates[i]
                if bit and not (adj[i]&win):
                    win.add(i)
            assert all(not (adj[i]&win) for i in win)
            for i in win:
                probs[i] += weight
            stats["global_assignments"] += 1
        assert all(probs[i]==Q(3,7)*z[i] for i in order)
    return watch,rates,marginal


def stabilize(order,watch,rates,marginal,W,stats):
    influence = {i:{e for e in order if i in watch[e]} for i in order}
    colors = []
    for i in order:
        for C in colors:
            if all(not (influence[i]&influence[j]) for j in C):
                C.append(i)
                break
        else:
            colors.append([i])
    def values():
        return [sum(w[e]*marginal(e) for e in order) for w in W]
    before = values()
    for C in colors:
        coeff = [{} for _ in W]
        for i in C:
            old = rates[i]
            rates[i] = Q(1)
            plus = {e:marginal(e) for e in influence[i]}
            rates[i] = Q(0)
            minus = {e:marginal(e) for e in influence[i]}
            rates[i] = old
            for j,w in enumerate(W):
                coeff[j][i] = sum(w[e]*(plus[e]-minus[e]) for e in influence[i])
        while True:
            active = [i for i in C if 0<rates[i]<1]
            if len(active)<=len(W):
                break
            d = kernel(coeff, active[:len(W)+1])
            step = min(((1 if y>0 else 0)-rates[i])/y for i,y in d.items())
            assert step>0
            for i,y in d.items():
                rates[i] += step*y
                assert 0<=rates[i]<=1
            stats["color_steps"] += 1
        assert before==values()
    unresolved = {i for i,y in rates.items() if 0<y<1}
    assert len(unresolved)<=len(W)*len(colors)
    taken = {e for e in order if not watch[e]&unresolved and marginal(e)==1}
    for e in order:
        if not (watch[e]&unresolved):
            assert marginal(e)==int(e in taken)
    return taken


def run(E,x,W,l,stats):
    z = project(E,x,W,stats)
    order,adj = peel(E,z,len(W),l,stats)
    watch,rates,marginal = coin_tables(order,adj,z,stats)
    chosen = stabilize(order,watch,rates,marginal,W,stats)
    assert all(not adj[i]&chosen for i in chosen)
    for w in W:
        assert sum(w[i] for i in chosen)<=Q(3,7)*dot(w,x)
    stats["instances"] += 1
    stats["taken"] += len(chosen)


def tests():
    stats = Counter()
    rng = Random(20261227)
    fano = [{i,(i+1)%7,(i+3)%7} for i in range(7)]
    run(fano, [Q(1,3)]*7, [[1]*7], 3, stats)
    assert stats["tight_7_3"]>=1 and stats["marked"]==7 and stats["certain"]==1
    # Marking can stall on a small core, even at an extreme point with r equalities.
    core = [{0,1,2}]*4
    run(core,[Q(1,4)]*4,[[int(i==j) for j in range(4)] for i in range(3)],2,stats)
    assert stats["residual"]==4
    # Repeated disjoint components force nontrivial same-color eliminations.
    copies = [{v+7*i for v in e} for i in range(15) for e in fano]
    run(copies,[Q(1,3)]*105,[[1]*105,[int(i%7==0) for i in range(105)]],2,stats)
    assert stats["taken"]>0 and stats["color_steps"]>0
    for _ in range(350):
        k = rng.randint(2,9)
        E = [set(rng.sample(range(8),rng.randint(1,3))) for i in range(k)]
        b = [rng.randint(1,7) for _ in E]
        load = [sum(b[i] for i,e in enumerate(E) if v in e) for v in range(8)]
        x = [Q(b[i],max(load[v] for v in e)) for i,e in enumerate(E)]
        W = [[Q(rng.randint(0,7),rng.randint(1,5)) for i in E]
             for j in range(rng.randint(1,3))]
        run(E,x,W,rng.randint(1,5),stats)
    print("projection, bounded peeling, marginal reconstruction and stabilization",dict(stats))


def shifts():
    seqs = edges = windows = 0
    for K,rho in [(2,Q(5,4)),(3,Q(3,2)),(5,Q(4,3))]:
        factors = (rho+Q(1,100),rho**2,rho**K, rho**(K+1)+10**8)
        W = rho**(2*K)
        for seq in product(factors,repeat=5):
            price = [Q(1)]
            for factor in seq:
                price.append(price[-1]/factor)
            q = [0]
            for a,b in zip(price,price[1:]):
                q.append(q[-1]+max(g for g in range(1,K+1) if rho**g*b<=a))
            paid = [Q() for _ in price]
            for s in range(K):
                group = [(j-s)//K for j in q]
                for i in range(len(price)):
                    for t in range(i+1,len(price)):
                        if group[t]>group[t-1]:
                            paid[i] += price[t]
                        if group[i]==group[t]:
                            assert price[i]<=W*price[t]/rho
                            windows += 1
            for u,c in zip(price,paid):
                assert c<=u/(rho-1)
                edges += 1
            seqs += 1
    print("geometric gaps",seqs,"price sequences",edges,
          "edge charges",windows,"same-block pairs")


def constants():
    assert 2*11**12<12**12
    for h in (2,16,1024,8192,16384):
        q = Q(1,h)
        p = Q(3,7)*(1-q)
        assert (2+q)*p<=Q(6,7)
        # Substitute K=H^2 and tau=1/(12(A+1)H^2) before expanding A.
        m = q+q*q
        cost_a = 2*q+2*m
        cost_x = 2*q+(1+p)*(2+q)*m+m
        ratio = (3-2*p+(1-p)*cost_a+cost_x)/(2-p)
        print("H",h,"bound",ratio,"approx",round(float(ratio),12))
    assert ratio==Q(1081141001189441533,792646728556740608)<Q(341,250)
    assert (3-2*Q(3,7))/(2-Q(3,7))==Q(15,11)


if __name__=="__main__":
    assert __debug__
    constants()
    shifts()
    tests()
    print("PASS")
