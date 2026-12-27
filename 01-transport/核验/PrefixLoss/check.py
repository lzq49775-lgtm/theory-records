"""One-step brute force, end-to-end prefix checks, and interface checks. Run python -B check.py."""
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from random import Random

from solve68 import solve68, solve
import pfct

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'PFCT'))
# Reuse only the older blind audit's enumeration of ALL legal states and optimal choices.
from check_states import arrangements, optimal_choices, words

stats = Counter()


def step(a, initial, n, pairs, V, g0, P0):
    """Current rows 0..n-1, future rows n..len(a)-1. All capacities are integral."""
    W, c, g, P = set(range(len(a))), list(initial), dict(g0), set(P0)
    h0, p0 = len(W)-len(g), len(P)
    mixed_current = set(range(n)) - g.keys()
    # For an unpaired row store its root, the V column funding it (None if ordinary),
    # and the capacity currently charged to that root.
    ledger = {i: (i, None, a[i]) for i in W - g.keys()}
    hits = set()

    def validate():
        assert W == g.keys() | ledger.keys() and not g.keys() & ledger.keys()
        assert len(set(g.values())) == len(g) and not P & set(g.values())
        assert all(a[i] <= c[j] for i,j in g.items())
        assert len({x[0] for x in ledger.values()}) == len(ledger)
        for i, (root, j, budget) in ledger.items():
            assert budget >= a[i]
            if j is None:
                assert budget == a[i] and root not in g0
            else:
                assert j in V and g0[root] == j and initial[j] == budget
        assert sum(c[j] for j in P) >= sum(x[2] for x in ledger.values())

    validate()
    P.update(V)
    for i,j in list(g.items()):
        if j in V:
            del g[i]
            ledger[i] = i, j, c[j]
    validate()
    saved = 0
    for i,j in pairs:
        assert c[j] == initial[j] >= a[i] and j not in V
        assert all(c[j] <= c[z] for z in V if c[z] >= a[i])
        z = next((x for x in g if g[x] == j), None)
        if i in g:
            old = g.pop(i)
            assert c[old] >= c[j]
            if z is not None and z != i:
                g[z] = old
                stats["ideal_swap"] += 1
            if j in P:
                P.remove(j)
                P.add(old)
                stats["mixed_swap"] += 1
        else:
            root, src, budget = ledger.pop(i)
            if z is not None:
                del g[z]
                if src is not None:
                    assert budget >= c[j] >= a[z]
                    ledger[z] = root, src, budget
                    stats["funded_displacement"] += 1
                    if a[z] > a[i]:
                        saved += 1
                        stats["funded_larger"] += 1
                else:
                    if a[z] > a[i]:
                        assert z >= n and root not in hits and root in mixed_current
                        P.add(j)
                        hits.add(root)
                        stats["ordinary_larger"] += 1
                    ledger[z] = root, None, a[z]
                if z < n:
                    stats["same_group_chain"] += 1
        W.remove(i)
        c[j] -= a[i]
        validate()
    for i in sorted(W & set(range(n))):
        assert i in ledger
        del ledger[i]
        left = a[i]
        for j in V:
            sent = min(left, c[j])
            c[j] -= sent
            left -= sent
        assert left == 0
        W.remove(i)
        validate()
    assert all(c[j] < initial[j] for j in V) and sum(c[j] > 0 for j in V) <= 1
    P = {j for j in P if c[j] > 0}
    validate()
    assert len(P) <= p0 + len(hits) + bool(V)
    assert len(P) <= p0 + n
    assert len(ledger) <= h0 + max(0, len(V)-1)
    # Every initial segment of the future rows is a valid restricted horizon.
    for cutoff in range(n, len(a)+1):
        old = len(set(range(cutoff)) - g0.keys())
        new = len(set(range(n, cutoff)) - g.keys())
        assert new <= old + max(0, len(V)-1)
    return len(P), saved


def exhaustive():
    for curr in words(3):
        for c in words(4):
            if sum(curr) >= sum(c):
                continue
            stats["local_inputs"] += 1
            for pairs,V in optimal_choices(curr, c):
                stats["local_choices"] += 1
                for future in words(2):
                    a = curr + future
                    if sum(a) > sum(c):
                        continue
                    for g,P,_ in arrangements(a, c):
                        step(a, c, len(curr), pairs, V, g, P)
                        stats["transitions"] += 1

    a, c = (1,1,5,2,2), (3,3,2,2,2,2,2)
    pairs,V = pfct.choose(a, c, [0,1,2])
    assert step(a, c, 3, pairs, V, {0:0,1:1,3:2,4:3}, {4,5,6}) == (4,2)


def check_prefix(a, c, f, support):
    rs, ds, touched = [0], [0], set()
    for i,edges in enumerate(support):
        assert edges
        rs.append(rs[-1]+len(edges)-1)
        ds.append(ds[-1]+len(edges & touched))
        touched.update(edges)
        stats["comparison_rows"] += 1
    for q in (6,7,8):
        for _,_,log,groups in pfct.candidates(a,c,f,q,trace=True):
            if not groups:
                continue
            stats["phases"] += 1
            W, i = [0], [0,0]
            for start,stop,d,e,_ in log:
                h = i[-1]
                w = max(0,d-1)
                assert start == h and e <= w
                assert w <= h + 2*rs[stop] + ds[stop]
                assert w <= (i[-2] + 2*(rs[stop]+ds[stop]) + rs[h]+ds[h] + sum(W[:-1]))
                # Nonideal rows among first h rows for the enlarged prefix [0, stop).
                deg = Counter(j for row in support[:stop] for j in row)
                bad = sum(len(row)>1 or deg[next(iter(row))]>1 for row in support[:h])
                assert bad <= rs[h]+ds[h]+ds[stop]
                W.append(w)
                i.append(stop)
                stats["group_bounds"] += 1
                if len(i) >= 5 and sum(W[:-2]):
                    stats["positive_history"] += 1


def multiple_groups():
    # Every nonempty 3-by-3 binary support with no isolated row/column.
    for mask in range(1, 1<<9):
        x = [[(mask>>(3*i+j))&1 for j in range(3)] for i in range(3)]
        a, c = list(map(sum,x)), list(map(sum,zip(*x)))
        if min(a+c) > 0:
            check_prefix(a, c, (49,7,1), [{j for j,v in enumerate(row) if v} for row in x])
            stats["binary_matrices"] += 1
    # Random balanced flow matrices with an explicit feasible comparison support.
    rng = Random(68197)
    for trial in range(1000):
        n,m = rng.randrange(3,10),rng.randrange(3,12)
        x = [[0]*m for _ in range(n)]
        for i in range(n):
            x[i][rng.randrange(m)] = rng.randint(1,25)
        for j in range(m):
            if not any(row[j] for row in x):
                x[rng.randrange(n)][j] = rng.randint(1,25)
        for _ in range(rng.randrange(4)):
            x[rng.randrange(n)][rng.randrange(m)] += rng.randint(1,25)
        a, c = list(map(sum,x)), list(map(sum,zip(*x)))
        f = tuple(sorted((rng.choice([0,1,2,5,6,7,8,49,300,512,2401,40000]) for _ in a), reverse=True))
        check_prefix(a,c,f,[{j for j,v in enumerate(row) if v} for row in x])
        stats["seeded_matrices"] += 1
        if trial < 50:
            aa, cc, ff = [[Q(v,k) for v in row] for row,k in ((a,3),(c,3),(f,11))]
            sol = solve68(aa,cc,ff)
            assert sol == min((solve(aa,cc,ff,base=q) for q in (6,8)),key=lambda x:x[0])
            cost,y = sol
            assert all(min(row) >= 0 for row in y)
            assert list(map(sum,y)) == aa and list(map(sum,zip(*y))) == cc
            assert cost == sum(v for v,row in zip(ff,y) for z in row if z)
            stats["rational_interfaces"] += 1
    assert solve68([1,2],[2,1],[0,0])[0] == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    exhaustive()
    multiple_groups()
    print(dict(sorted(stats.items())))
