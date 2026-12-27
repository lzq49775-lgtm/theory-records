"""Rational PFCT-S star blocks, including the positive packing solver.

Inputs c, a, h, u are positive remaining column capacities, sorted row
amounts (in decreasing fee order), tier numbers, and decreasing tier
prices. All routines are for small demonstration instances.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import ceil
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from tiered import fill, cost
from peel_half import round_half
from peel import dot


@dataclass(frozen=True)
class Star:
    rows: tuple
    cols: tuple
    shipments: tuple
    residue: tuple
    k: tuple
    amount: tuple
    profit: F

    def vertices(self):
        return set(self.rows)|{-1-j for j in self.cols}


def make(a,c,h,u,rows,cols,release):
    """Every selected column has its own expiration tier."""
    take = sum(a[i] for i in rows)
    if take > sum(c[j] for j in cols):
        return None
    first = h[rows[0]]
    profit = u[first] - sum(u[t] for t in release if t<len(u))
    if profit <= 0:
        return None
    v = {j:c[j] for j in cols}
    pre = []
    if len(cols)==1:
        for i in rows:
            v[cols[0]] -= a[i]
            pre.append((i,cols[0],a[i]))
    else:
        for _,j in sorted(zip(release,cols),key=lambda pair:(-pair[0],pair[1])):
            z = min(take,v[j])
            if z:
                pre.append((rows[0],j,z))
            v[j] -= z
            take -= z
        assert not take
    k = tuple(sum(first<=t<b for b in release) for t in range(len(u)))
    mass = tuple(sum(a[i] for i in rows if h[i]<=t) for t in range(len(u)))
    return Star(rows,cols,tuple(pre),tuple(v[j] for j in cols),k,mass,profit)


def generate(a,c,h,u):
    for nr,nc in ((1,1),(1,2),(2,1)):
        for rows in combinations(range(len(a)),nr):
            for cols in combinations(range(len(c)),nc):
                for release in product(range(h[rows[-1]],len(u)+1),repeat=nc):
                    e = make(a,c,h,u,rows,cols,release)
                    if e is not None:
                        yield e


def charge(e,c,t,l):
    return e.k[t]*l-e.amount[t]+sum(max(0,c[j]-l)-max(0,v-l)
                                     for j,v in zip(e.cols,e.residue))


def data(a,c,h,s,E):
    levels = list(range(len(s)))
    cap = [sum(x for x,u in zip(a,h) if u<=t) for t in levels]
    knots = sorted({0,*c,*(v for e in E for v in e.residue)})
    def gap(t,l):
        return s[t]*l+sum(max(0,x-l) for x in c)-cap[t]
    return levels,knots,gap


def constraints(a,c,h,s,E):
    """Remove individually infeasible stars. Drop vacuous and duplicate rows."""
    levels,knots,gap = data(a,c,h,s,E)
    rows = []
    for v in sorted(set().union(*(e.vertices() for e in E))):
        rows.append(([int(v in e.vertices()) for e in E], F(1)))
    for t in levels:
        rows.append(([e.k[t] for e in E], F(s[t])))
        for l in knots:
            b = gap(t,l)
            if b<0:
                return None, None
            rows.append(([max(0,charge(e,c,t,l)) for e in E], F(b)))
    good = [i for i in range(len(E)) if all(row[i]<=b for row,b in rows)]
    norm = [tuple(F(row[i],b) for i in good) for row,b in rows if b>0]
    B = list(dict.fromkeys(row for row in norm if any(row)))
    return [E[i] for i in good], B


def pack(B, profit, H, counts):
    """Multiplicative weights with optional verified early exit by weak duality."""
    n, m = len(profit),len(B)
    if not n:
        return []
    zeta = F(1,2*H)
    w,load,h = [F(1)]*m,[F(0)]*m,[0]*n
    cols = [tuple((k,v) for k,v in enumerate(col) if v) for col in zip(*B)]
    assert all(max(v for k,v in col)==1 for col in cols)
    upper = sum(profit)
    used, earned = F(0),F(0)
    ceiling = m/(zeta*zeta)
    while used<ceiling:
        ratios = [c/sum(w[k]*v for k,v in col) for c,col in zip(profit,cols)]
        i = max(range(n),key=ratios.__getitem__)
        upper = min(upper,sum(w)*ratios[i])
        if used and earned >= (1-F(1,H))*upper*used:
            counts["early dual stops"] += 1
            break
        h[i] += 1
        earned += profit[i]
        for k,v in cols[i]:
            load[k] += v
            w[k] *= 1+zeta*v
        used = max(load)
        counts["packing updates"] += 1
    x = [F(v,used) for v in h]
    assert max(dot(x,row) for row in B) <= 1
    assert sum(h)<=ceil(m*ceiling)
    return x


def capped_power(x,n,lim):
    out = 1
    while n:
        if n&1:
            out = min(lim,out*x)
        n //= 2
        x = min(lim,x*x)
    return out


def error_budget(n,D,r,m):
    # When A_n >= m, the true minimizing threshold is already zero.
    # No prefix can use more than the original m columns.
    small = 15*D*r+ceil(F(30*n,D))
    if small>=m:
        return m
    return min(m,small+r*capped_power(3*D,3*(3*D*(3*D*D+4*D)+2),m))


def threshold(a,c,h,s,E,x,limit):
    levels,knots,gap = data(a,c,h,s,E)
    W = [[e.profit] for e in E]
    tilts = []
    for t in levels:
        def phi(l):
            return gap(t,l) - dot([charge(e,c,t,l) for e in E],x)/2
        l = min(knots,key=lambda v:phi(v)+2*limit*v)
        assert phi(l)>=0
        tilts.append(l)
        for e,w in zip(E,W):
            n_plus = sum(v<=l<c[j] for v,j in zip(e.residue,e.cols))
            n_minus = sum(v<l<=c[j] for v,j in zip(e.residue,e.cols))
            w.extend([e.k[t],max(0,charge(e,c,t,l)),n_plus,n_minus])
    return W,tilts


def place(a,c,h,s,E,S):
    """Reserve shipments first. Then fill from the largest remaining columns."""
    X = [[F(0) for _ in c] for _ in a]
    v, reserved = list(c),set()
    for i in S:
        e = E[i]
        assert not reserved&set(e.rows)
        reserved.update(e.rows)
        for row,col,amount in e.shipments:
            X[row][col] += amount
            v[col] -= amount
            assert v[col]>=0
    order = sorted(range(len(v)),key=lambda j:(-v[j],j))
    rows = [i for i in range(len(a)) if i not in reserved]
    use = set()
    excess = []
    for t,guess in enumerate(s):
        fill(a,v,[i for i in rows if h[i]==t],
             [j for j in order if v[j]],X)
        for i in rows:
            if h[i]==t:
                use.update(j for j,x in enumerate(X[i]) if x)
        base = guess - sum(E[i].k[t] for i in S)
        assert base>=0
        excess.append(max(0,len(use)-base))
    assert [sum(row) for row in X]==list(a)
    assert tuple(x+y for x,y in zip(v,map(sum,zip(*X))))==tuple(c)
    assert sum(0<w<q for w,q in zip(v,c))<=len(a)
    return X,excess


def block(a,c,f,h,u,D,H,stats=None):
    """Solve a low block. Return an exact matrix, and its actual row charges."""
    counts = Counter() if stats is None else stats
    n,m,L = len(a),len(c),len(u)
    assert H>=2 and D>=2 and min(a)>0 and min(c)>0 and sum(a)<=sum(c)
    assert sorted(h)==list(h) and set(h)==set(range(L))
    assert all(u[t]>u[t+1] for t in range(L-1)) and u[-1]>0
    assert all(0<z<=u[t] for z,t in zip(f,h))
    delta = [v-t for v,t in zip(u,(*u[1:],0))]
    E0 = list(generate(a,c,h,u))
    best = None
    limit = error_budget(n,D,1+4*L,m)
    for s in combinations_with_replacement(range(1,m+1),L):
        E,B = constraints(a,c,h,s,E0)
        if E is None:
            counts["infeasible guesses"] += 1
            continue
        x = pack(B,[e.profit for e in E],H,counts)
        E1 = [e for e,p in zip(E,x) if p]
        x1 = [p for p in x if p]
        W,tilts = threshold(a,c,h,s,E1,x1,limit)
        S = round_half([e.vertices() for e in E1],x1,W,n,D,counts)
        X,excess = place(a,c,h,s,E1,S)
        val = cost(f,X)
        assert max(excess)<=4*limit
        assert val <= sum(f)+dot(delta,s)+dot(delta,excess)-sum(E1[i].profit for i in S)
        assert all(sum(w[i] for i in S)<=dot(w,x1)/2 for w in zip(*W))
        if best is None or val<best[0]:
            best = val,X
        counts["feasible guesses"] += 1
        counts["positive tilts"] += sum(t>0 for t in tilts)
    assert best is not None
    return best
