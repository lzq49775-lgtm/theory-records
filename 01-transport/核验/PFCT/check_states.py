"""Run with python -B. Enumerate legal comparison states, not optimal flows."""
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "05_Matching"))
import pfct
from joint import solve_joint
from fractions import Fraction as F

stats = Counter()

def subsets(universe):
    for size in range(len(universe)+1):
        yield from combinations(universe, size)

def injections(a, c):
    for rows in subsets(range(len(a))):
        for cols in permutations(range(len(c)),len(rows)):
            if all(a[i] <= c[j] for i,j in zip(rows, cols)):
                yield dict(zip(rows, cols))

def arrangements(a,c):
    for g in injections(a,c):
        for pool in subsets(sorted(set(range(len(c))) - set(g.values()))):
            score = sum(a[i] for i in g) + sum(c[j] for j in pool)
            if score >= sum(a):
                yield g, pool, (len(pool), -score)

def optimal_choices(a,c):
    # The enumeration has no monotone matching / non-crossing restriction.
    opts = list(arrangements(a,c))
    best = min(v for _,_,v in opts)
    allowed = {(frozenset(g), frozenset(pool)) for g,pool,v in opts if v == best}
    actual, actual_pool = pfct.choose(a, c+(0,), list(range(len(a))))
    assert (frozenset(dict(actual)), frozenset(actual_pool)) in allowed
    for rows,pool in sorted(allowed, key=lambda x:tuple(map(sorted,x))):
        pairs = []
        available = set(range(len(c))) - pool
        for i in sorted(rows, key=lambda i:(-a[i],i)):
            j = min((j for j in available if c[j] >= a[i]),key=lambda j:(c[j],j))
            pairs.append((i,j))
            available.remove(j)
        for i in set(range(len(a))) - rows:
            assert all(c[j] < a[i] for j in available)
            assert all(a[r] >= a[i] or c[j] < a[i] for r,j in pairs)
        if (rows,pool) == (frozenset(dict(actual)),frozenset(actual_pool)):
            assert pairs == actual
        yield pairs, sorted(pool, key=lambda j:(-c[j],j))

def simulate(n, a, initial, pairs, pool, ideal, mixed, strict=True):
    W, c, g, P = set(range(len(a))), list(initial), dict(ideal), set(mixed)
    def validate():
        assert set(g) <= W and len(set(g.values())) == len(g)
        assert not (P & set(g.values()))
        assert all(a[i] <= c[j] for i,j in g.items())
        assert sum(c[j] for j in P) >= sum(a[i] for i in W - g.keys())
        return len(W)-len(g), len(P), len(P)+len(g)
    h,p,Q = validate()
    for i,j in list(g.items()):
        if j in pool:
            P.add(g.pop(i))
    validate()
    evicted = []
    for i,j in pairs:
        z = next((z for z in g if g[z] == j), None)
        if i in g:
            old = g.pop(i)
            assert c[j] <= c[old]
            if z is not None and z != i:
                stats["swap"] += 1
                g[z] = old
            if j in P:
                stats["transfer"] += 1
                P.remove(j)
                P.add(old)
        elif z is not None:
            del g[z]
            if a[z] > a[i]:
                stats["evict_larger"] += 1
                P.add(j)
                evicted.append(z)
            else:
                stats["evict_smaller_or_equal"] += 1
        W.remove(i)
        c[j] -= a[i]
        validate()
    unused = set(pool)
    for i in sorted(W & set(range(n))):
        assert i not in g
        left = a[i]
        for j in pool:
            flow = min(c[j],left)
            if flow: unused.discard(j)
            c[j] -= flow
            left -= flow
        assert not left
        W.remove(i)
        validate()
    assert not unused and sum(c[j] > 0 for j in pool) <= 1
    P = {j for j in P if c[j]}
    H,L,R = validate()
    result = (len(evicted), H, L, p + H + bool(pool))
    if strict:
        assert len(set(evicted)) == len(evicted) and set(evicted) <= W - g.keys()
        assert R <= Q and H <= h + max(0,len(pool)-1) and L <= result[-1]
    return result

def words(limit):
    for size in range(1,limit+1):
        yield from combinations_with_replacement(range(1,4),size)

def main():
    for a in words(3):
        for c in words(3):
            if sum(a) > sum(c): continue
            stats["dp"] += 1
            for pairs,pool in optimal_choices(a,c):
                stats["choices"] += 1
                for future in words(2):
                    if sum(a+future) > sum(c): continue
                    for g,P,_ in arrangements(a+future,c):
                        simulate(len(a), a+future, c, pairs,pool,g,P)
                        stats["states"] += 1
    print(dict(sorted(stats.items())))
    # Deliberately violate one hypothesis at a time. These are not pfct.py outputs.
    a,c = (4,)*4+(3,)*4+(4,), (4,)*4+(16,)
    assert len(pfct.choose(a,c,list(range(8)))[1]) == 1
    r = simulate(8,a,c,[(i+4,i) for i in range(4)],[4],dict(enumerate(range(4))),{4},False)
    assert r == (4,1,4,3)
    print("omitting max score:",r)
    r = simulate(4,(4,4,3,3,4),(4,4,5,5),[(2,0),(3,1),(0,2),(1,3)],[],{0:0,1:1},{2,3},False)
    assert r == (2,1,4,3)
    print("omitting descending order:",r)
    assert pfct.choose([1,2], [1,2],[0]) == ([(0,0)],[])
    assert len(pfct.choose([1,2],[1,1],[1])[1]) == 2
    # Relabelled, rational inputs, tied fees, zeros, and exact bucket boundaries.
    a,b,f = [F(1,3),1,1,F(2,3),F(4,3)], [F(7,3),F(2,3),F(2,3),F(2,3)], [0,7,7,11,1]
    sol = solve_joint(a,b,f)
    assert sol == min([pfct.solve(a,b,f,q) for q in (7,11)], key=lambda v:v[0])
    cost,x = sol
    assert all(min(row) >= 0 for row in x) and list(map(sum,x)) == a and list(map(sum,zip(*x))) == b
    assert sum(w for w,row in zip(f,x) for z in row if z>0) == cost
    print("joint exact cost:", cost)

if __name__ == "__main__":
    main()
