"""Recover the exact ladder currents from a compact coordinate design.

No solver and no external packages are required. The CSV entries are
X = K_B(u) and s = L - v, multiplied by 100000. See the manuscript.
"""

from fractions import Fraction as F
from math import lcm
import csv
from verify import DATA, read, check_lower, require, CRITICAL, EQUAL


def build(tag):
    pairs = {}
    with (DATA / (tag + "_design.csv")).open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            j, i, X, s = map(int, row.values())
            require((j, i) not in pairs, "repeated coordinate")
            pairs[j, i] = F(X, 10**5), F(s, 10**5)
    return from_points(tag, pairs)


def from_points(tag, pairs, m=16, n=24):
    """Construct a full exact network from a rational coordinate array."""
    require(tag in {"critical", "equal"}, "unknown benchmark")
    bands = CRITICAL if tag == "critical" else EQUAL
    _, a, d, L = bands
    ell = L - d
    require(set(pairs) == {(j, i) for j in range(m + 1) for i in range(n + 1)}, "incomplete grid")
    nodes = [(F(0), F(L))]

    def id_of(j, i):
        return 1 + j * (n + 1) + i

    for j in range(m + 1):
        for i in range(n + 1):
            X, s = pairs[j, i]
            require(0 < X < a + 64 and 0 < s <= ell, "outside common material rectangle")
            require((s == ell) == (i == n), "exit location")
            nodes.append((X if X <= a else a + (X - a) / 64, L - s))
    X, s = pairs[m, 0]
    require(X < a, "bypass start")
    delta = (L - X) / (1 + ell - s + F(a, 64))
    junction = X + delta * (1 + ell - s)
    require(a < junction < L, "bypass junction")
    J = len(nodes)
    H = J + 1
    nodes.extend([(junction, F(a)), (F(L), F(0))])
    A, C = {}, {}
    for j in range(m + 1):
        for i in range(n):
            X, s = pairs[j, i]
            Y, t = pairs[j, i + 1]
            Z, z = pairs[j - 1, i] if j else (F(0), F(0))
            require(Z < X < Y and z < s < t, "nonpositive increment")
            A[j, i] = (X - Z) / (s - z)
            C[j, i] = (Y - X) / (64 * (t - s))
    # Work backwards from unit reverse current in the A,C bypass.
    # At (j,i) the incoming horizontal and outgoing vertical flows are known.
    y, x = {}, {}
    for j in range(m, -1, -1):
        for i in range(n):
            f_in = x[j, i - 1] * C[j, i - 1] if i else F(0)
            r_in = x[j, i - 1] if i else F(0)
            r_out = y[j + 1, i] if j < m else F(i == 0)
            f_out = r_out * (A[j + 1, i] if j < m else delta)
            a0, c = A[j, i], C[j, i]
            require(a0 > c, "singular split")
            y[j, i] = (f_out - f_in + c * (r_in - r_out)) / (a0 - c)
            x[j, i] = r_in + y[j, i] - r_out
    edges = []

    def add(i, j, material, r, rate):
        require(r > 0 and rate > 0, "nonpositive witness current")
        edges.append([i, j, material, rate * r, r])

    for j in range(m + 1):
        for i in range(n):
            k = id_of(j, i)
            add(id_of(j - 1, i) if j else 0, k, "B", y[j, i], A[j, i])
            add(k, k + 1, "C", x[j, i], C[j, i])
        X, s = pairs[j, n]
        require(a < X < a + 64, "outlet band")
        beta = X / ell
        eps = (1 + ell - (X - a) / 64) / (1 + F(a, 64))
        cross = x[j, n - 1]
        inject = cross * (eps - C[j, n - 1]) / (beta - eps)
        add(0, id_of(j, n), "B", inject, beta)
        add(id_of(j, n), H, "C", inject + cross, eps)
    add(id_of(m, 0), J, "A", F(1), delta)
    add(J, H, "C", F(1), delta)
    D = lcm(*(v.denominator for w in nodes for v in w))
    N = lcm(*(v.denominator for e in edges for v in e[3:]))

    def integer(q):
        require(q.denominator == 1, "failed denominator clearing")
        return int(q)

    E = [[i, j, k, integer(f * N), integer(r * N)] for i, j, k, f, r in edges]
    P = [[integer(x * D), integer(y * D)] for x, y in nodes]
    totals = [sum(e[s] for e in E if e[0] == 0) for s in (3, 4)]
    return dict(bands=list(bands), temp_scale=D, nodes=P, edges=E, totals=totals)


if __name__ == "__main__":
    for tag in ("critical", "equal"):
        d = build(tag)
        require(d == read(DATA / (tag + "_ladder.json")), "stored and rebuilt ladder differ")
        ratio, weights = check_lower(d)
        print(
            tag,
            "identical reconstruction,",
            len(d["nodes"]),
            "nodes,",
            len(weights),
            "positive shared weights, ratio",
            f"{float(ratio):.12f}",
        )
