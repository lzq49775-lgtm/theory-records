"""Exact independent witness for the three-band result, Python 3.10+.

Generate the rods using antiderivatives, then verify the finished geometry
by integration over intersections, with no access to the intended edge flows.
All acceptance tests use exact fractions. No external package or solver.
"""
from fractions import Fraction as Q
from math import comb
from itertools import pairwise

O, H = (Q(0), Q(3)), (Q(3), Q(0))


def require(test, msg):
    if not test:
        raise ValueError(msg)


def make(n, t=Q(4, 3), z=None):
    require(n >= 1, "depth")
    if z is None:
        z = Q(1, 26 ** (n + 3))
    require(t > 1 and 0 < z <= 1, "material domain")
    laws = ((t, z, Q(1)), (Q(1), z, t), (z, Q(1), z))
    a = eps = Q(1, 1000)
    J, M = (Q(1), Q(1)), (1 + a, Q(2))
    rods = []

    def primitive(i, x):
        l, m, h = laws[i]
        return l*x + (m-l)*max(0, x-1) + (h-m)*max(0, x-2)

    def mix(p, q, f, r, lo=1, hi=0):
        x, y = p
        X, Y = q
        u, v = (primitive(i, X)-primitive(i, x) for i in (lo, hi))
        w, b = (primitive(i, y)-primitive(i, Y) for i in (lo, hi))
        det = v*w-u*b
        require(det > 0 and v*r > f*b and f*w > u*r, "rates do not bracket target")
        rods.extend([(p, q, lo, (v*r-f*b)/det), (p, q, hi, (f*w-u*r)/det)])

    def point(i, j):
        return (1-Q(1, 20**j * 26**(i-j)), 2+Q(1, 26**j * 20**(i-j)))

    miss_f = miss_r = Q(0)
    for i in range(n+1):
        for j in range(i+1):
            p = point(i, j)
            # Binomial multiplicities give one vertex per state at this level.
            k = Q(comb(i, j), 23**i)
            f = k * 13**j * 10**(i-j)
            r = k * 10**j * 13**(i-j)
            if i < n:
                mix(p, point(i+1, j), 10*f/23, 13*r/23)
                mix(p, point(i+1, j+1), 13*f/23, 10*r/23)
            elif f < r:
                mix(p, M, f, r)
                miss_f += f
            else:
                mix(p, J, f, r)
                miss_r += r
    core_r = 1-miss_r+eps
    core_f = (1-2*a)*core_r
    mix(J, H, 1-miss_f, miss_r, 0, 2)
    mix(O, M, core_f-miss_f, eps, 1, 2)

    def turn(p):
        return (3-p[0], 3-p[1])

    mirror = [(turn(q), turn(p), (1, 0, 2)[i], w) for p, q, i, w in rods]
    return laws, rods + mirror + [(M, turn(M), 2, core_r)]


def verify(laws, rods):
    """Given only material rows and (end states, material, weight) for each rod."""
    require(len(laws) == 3 and all(len(row) == 3 and all(
        isinstance(x, Q) and x > 0 for x in row) for row in laws), "nonpositive material")
    t, z, _ = laws[0]
    require(t > 1 and z <= 1 and laws == ((t, z, 1), (1, z, t), (z, 1, z)), "table")
    ids, states, edges, bal_f, bal_r = {}, [], [], [], []

    def add(p):
        if p not in ids:
            require(len(p) == 2 and all(isinstance(x, Q) and 0 <= x <= 3 for x in p), "state")
            ids[p] = len(states)
            states.append(p)
            edges.append(set())
            bal_f.append(Q(0))
            bal_r.append(Q(0))
        return ids[p]

    def integral(row, a, b):
        if a > b:
            return -integral(row, b, a)
        return sum(k * max(0, min(b, j+1)-max(a, j)) for j, k in enumerate(row))

    start, end = add(O), add(H)
    for p, q, label, w in rods:
        require(isinstance(w, Q) and w > 0, "nonpositive geometry")
        require(type(label) is int and 0 <= label < 3, "material index")
        i, j = add(p), add(q)
        require(i != j, "self loop")
        edges[i].add(j)
        edges[j].add(i)
        row = laws[label]
        f = w * integral(row, p[0], q[0])
        r = w * integral(row, q[1], p[1])
        bal_f[i] += f
        bal_f[j] -= f
        bal_r[i] += r
        bal_r[j] -= r
    seen, queue = {start}, [start]
    while queue:
        for j in edges[queue.pop()]:
            if j not in seen:
                seen.add(j)
                queue.append(j)
    require(len(seen) == len(ids), "disconnected")
    for bal in [bal_f, bal_r]:
        require(all(x == 0 for x in bal[2:]), "nodal balance")
        require(bal[start] == -bal[end] and bal[start] > 0, "terminal balance")
    # Recheck S independently on every linear segment of the SP comparison.
    S = (2*t+z)/(2+z)
    D = (S-1)/(2*S)
    path = [(Q(0), Q(3)), (S/t, Q(2)), (Q(1), 2-D), (Q(3, 2), Q(3, 2)),
            (Q(2), 1+D), (3-S/t, Q(1)), (Q(3), Q(0))]
    for (x, y), (X, Y) in pairwise(path):
        for a, b in [(x, X), (Y, y)]:
            require(0 <= a < b <= 3 and not any(a < j < b for j in (1, 2)), "unsplit band")
        for row in laws:
            require(integral(row, x, X) <= S*integral(row, Y, y), "SP ceiling")
    for row, p, q in [(laws[0], O, path[3]), (laws[1], path[3], H)]:
        w = 2/(2+z)
        require(w*integral(row, p[0], q[0]) == S and
                w*integral(row, q[1], p[1]) == 1, "SP attainment")
    F, R = bal_f[start], bal_r[start]
    gain = max(F, R)/min(F, R)/S
    require(gain <= 3, "universal bound")
    return len(ids), F, R, S, gain


def controls():
    laws, rods = make(3)
    count, f, r, s, g = verify(laws, rods)
    rev = [(q, p, i, w) for p, q, i, w in rods]
    require(verify(laws, rev) == (count, f, r, s, g), "orientation")
    p, q, i, w = rods[0]
    split = [(p, q, i, w/3), (p, q, i, 2*w/3)] + rods[1:]
    require(verify(laws, split) == (count, f, r, s, g), "parallel reduction")
    for alt in (rods[1:], [(p, q, i, 2*w)]+rods[1:], [(p, q, i, -w)]+rods[1:],
                [(p, q, 2, w)]+rods[1:], [(p, (q[0], Q(4)), i, w)]+rods[1:],
                [(p, (q[0], q[1]-Q(1, 10000)), i, w)]+rods[1:]):
        try:
            verify(laws, alt)
        except ValueError:
            continue
        raise ValueError("mutation accepted")
    for t, z in [(Q(4, 3), Q(0)), (Q(4, 3), Q(1, 2)), (Q(13, 10), Q(1, 10**9))]:
        try:
            make(3, t, z)
        except ValueError:
            continue
        raise ValueError("invalid construction accepted")
    print("PASS 2 invariances, 6 damaged networks and 3 invalid parameter choices")


if __name__ == "__main__":
    controls()
    for n in (1, 2, 3, 4, 151):
        table, rods = make(n)
        count, F, R, S, gain = verify(table, rods)
        print(f"depth={n} nodes={count} rods={len(rods)} "
              f"F={float(F):.12f} R={float(R):.12f} S={float(S):.12f} gain={float(gain):.12f}")
        if n == 151:
            require(Q(2019, 1000) < gain < Q(202, 100), "witness interval")
            require(F > R, "orientation of witness")
            print("PASS exact strict inequalities 2019/1000 < (F/R)/S < 202/100 and F > R")
