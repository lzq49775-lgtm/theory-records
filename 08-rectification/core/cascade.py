"""Two-material cascades approaching the sharp multiplier for 2n bands.

Python 3.10+, standard library. A port is stored as (u, s) with s = L-v.
The exported data contain the physical coordinates (u,v) and one positive
multiplier per rod. --check recomputes both flows directly from these data.
"""

from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path
import argparse
import json
from verify import require


def laws(n, t):
    require(type(n) is int and n >= 1 and type(t) is int and t >= 16, "n or t outside range")
    G = t**6
    inc = [G**i for i in range(n)]
    dec = list(reversed(inc))
    return [[t * x for x in inc] + inc[::-1], dec + [t * x for x in dec[::-1]]]


def build(n, t):
    k = laws(n, t)
    N = 2 * n
    integ = [list(accumulate(row, initial=0)) for row in k]

    def primitive(m, x):
        i = min(int(x), N - 1)
        return integ[m][i] + k[m][i] * (x - i)

    O = (Q(0), Q(0))
    H = (Q(N), Q(N))
    hub = (Q(n), Q(n))
    delta, eps = Q(1, t), Q(1, t * t)
    a, D = Q(t - 2), Q(t * t, 8)
    p = (a - 1) / (D - 1)
    idx = {O: 0}
    rods = []

    def add(x, y, forward, reverse):
        require(forward > 0 and reverse > 0 and x[0] < y[0] and x[1] < y[1], "bad port")
        rate = forward / reverse
        deltas = []
        for m in range(2):
            du = primitive(m, y[0]) - primitive(m, x[0])
            dv = primitive(m, N - x[1]) - primitive(m, N - y[1])
            deltas.append((du / dv, m, dv))
        (lo, i, small), (hi, j, large) = sorted(deltas)
        require(lo <= rate <= hi and lo < hi, "parallel synthesis")
        first = reverse * (hi - rate) / (hi - lo)
        for m, r, dv in ((i, first, small), (j, reverse - first, large)):
            if r:
                rods.append([idx.setdefault(x, len(idx)), idx.setdefault(y, len(idx)), m, str(r / dv)])

    def path(pts, f, r, reflect=False):
        if reflect:
            pts = [(N - x, N - s) for x, s in reversed(pts)]
        for x, y in zip(pts, pts[1:]):
            add(x, y, f, r)

    for j in range(1, n):
        P = (j - delta, j - eps)
        M = (j + delta, j + eps)
        W = (j + delta / 2, Q(j))
        Z = (j - 3 * delta / 4, Q(j))
        J = (j - delta / 2, Q(N - j))
        for reflect in (False, True):
            path([O, W, M], D * p, p, reflect)
            path([P, Z, J, H], D * p, p, reflect)
            path([P, M], 1 - p, 1 - p, reflect)
    prev = O
    for j in range(1, N):
        if j == n:
            add(prev, hub, a, Q(1))
            prev = hub
        else:
            add(prev, (j - delta, j - eps), a, Q(1))
            prev = (j + delta, j + eps)
    add(prev, H, a, Q(1))
    coords = [[str(u), str(N - s)] for u, s in idx]
    return {"n": n, "t": t, "nodes": coords, "hot": idx[H], "edges": rods}


def check(doc):
    n, t = doc["n"], doc["t"]
    k = laws(n, t)
    N = 2 * n
    # SP certificate and a matching two-rod design, verified band by band.
    for row in k:
        require(all(0 < row[i] <= t * row[N - 1 - i] for i in range(N)), "comparison")
    require(sum(k[0][:n]) == t * sum(k[0][n:]) and sum(k[1][n:]) == t * sum(k[1][:n]), "bilayer")
    require(all(type(x) is str and type(v) is str for x, v in doc["nodes"]), "exact coordinates")
    pts = [(Q(x), Q(v)) for x, v in doc["nodes"]]
    H = doc["hot"]
    require(type(H) is int and 0 < H < len(pts), "terminal index")
    require(pts[0] == (0, N) and pts[H] == (N, 0) and len(set(pts)) == len(pts), "terminals")
    require(all(0 <= min(p) <= max(p) <= N for p in pts), "temperatures")

    # Independent integration by splitting the physical temperature interval.
    def integ(m, x, y):
        return sum(
            k[m][j] * (min(y, j + 1) - max(x, j))
            for j in range(int(x), min(N, int(y) + 1))
            if min(y, j + 1) > max(x, j)
        )

    bal = [[Q(0), Q(0)] for _ in pts]
    adj = [set() for _ in pts]
    for i, j, m, weight in doc["edges"]:
        require(all(type(x) is int for x in (i, j, m)) and type(weight) is str, "edge format")
        require(0 <= i < len(pts) and 0 <= j < len(pts) and m in (0, 1), "edge range")
        adj[i].add(j)
        adj[j].add(i)
        w = Q(weight)
        x, y = pts[i]
        X, Y = pts[j]
        require(w > 0 and x < X and Y < y, "geometry or orientation")
        for col, val in enumerate((w * integ(m, x, X), w * integ(m, Y, y))):
            bal[i][col] += val
            bal[j][col] -= val
    active = {0}
    stack = [0]
    while stack:
        nxt = adj[stack.pop()] - active
        active.update(nxt)
        stack.extend(nxt)
    require(len(active) == len(pts), "disconnected")
    require(all(z == [0, 0] for j, z in enumerate(bal) if j not in {0, H}), "node imbalance")
    F, R = bal[0]
    a = Q(t - 2)
    D = Q(t * t, 8)
    p = (a - 1) / (D - 1)
    require(bal[H] == [-F, -R] and F == a + (N - 2) * p * D and R == 1 + (N - 2) * p, "terminal flows")
    require(N - 1 - Q(10 * (N - 1) ** 2, t) < F / R / t < N - 1, "asymptotic estimate")
    return F / R / t


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--n", type=int, help="half the number of temperature bands")
    cli.add_argument("--t", type=int, default=10000, help="integer at least 16")
    cli.add_argument("--output", type=Path, help="save one full design as JSON")
    cli.add_argument("--check", type=Path, help="validate one saved design")
    opt = cli.parse_args()
    if opt.output and (opt.check or opt.n is None):
        cli.error("--output requires --n and cannot be combined with --check")
    if opt.check:
        print(check(json.loads(opt.check.read_text(encoding="utf-8"))))
    else:
        for n in [opt.n] if opt.n is not None else [1, 2, 3, 4, 6, 10, 20]:
            d = build(n, opt.t)
            gain = check(d)
            print(
                f"{2 * n:2} bands, {len(d['nodes']):4} nodes, {len(d['edges']):4} rods, "
                f"R/SP = {gain} = {float(gain):.9f}, limit {2 * n - 1}"
            )
            if opt.output and opt.n is not None:
                with opt.output.open("x", encoding="utf-8") as f:
                    json.dump(d, f, indent=1)
                    f.write("\n")
