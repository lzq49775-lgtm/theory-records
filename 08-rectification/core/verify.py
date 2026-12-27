"""Independent exact checker for the supplied thermal diode certificates.

Python 3.10+, standard library only. The optimization package is never imported.
Every test involving a certificate value uses integers or fractions. Decimal
strings in the summary are for the reader. See the paper for the lifting proof.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import argparse
import json
import math

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
CRITICAL, EQUAL = (0, 16, 17, 21), (0, 1, 2, 3)
K = ((1, 1, 1), (1, 64, 1), (1, 64, 64))
MATS = dict(zip("ABC", K))
TWO = (0, 3, 11, 12)
TWO_MATS = {"A": (1, 1, 1), "B": (16, 1, 160)}


def require(predicate, message):
    if not predicate:
        raise ValueError(message)


def integers(row, n):
    return type(row) is list and len(row) == n and all(type(v) is int for v in row)


def check_data(bands):
    require(integers(bands, 4) and tuple(bands) in (CRITICAL, EQUAL), "band mismatch")


def primitive(bands, label, x, scale):
    """scale times integral from 0 to x/scale, measured in band coordinates."""
    return sum(
        value * max(0, min(x, scale * b) - scale * a)
        for value, a, b in zip((TWO_MATS if tuple(bands) == TWO else MATS)[label], bands, bands[1:])
    )


def check_lower(doc):
    bands = doc["bands"]
    if integers(bands, 4) and tuple(bands) == TWO:
        labels = TWO_MATS
    else:
        check_data(bands)
        labels = MATS
    pts, edges = doc["nodes"], doc["edges"]
    n = len(pts)
    D = doc["temp_scale"]
    require(type(D) is int and D > 0 and n >= 2, "invalid dimensions")
    L = bands[-1] * D
    require(all(integers(p, 2) and min(p) >= 0 and max(p) <= L for p in pts), "temperature range")
    require(pts[0] == [0, L] and pts[-1] == [L, 0], "terminal data")
    div = [[0, 0] for _ in pts]
    adj = [set() for _ in pts]
    weights = []
    for no, (a, b, m, f, r) in enumerate(edges):
        require(
            integers([a, b, f, r], 4) and m in labels and 0 <= a < n and 0 <= b < n and a != b,
            f"bad edge {no}",
        )
        adj[a].add(b)
        adj[b].add(a)
        delta = [primitive(bands, m, pts[b][s], D) - primitive(bands, m, pts[a][s], D) for s in (0, 1)]
        # One positive area-to-length multiplier must explain both experiments.
        require(delta != [0, 0], f"unused edge {no}")
        w = Fraction(D * f, delta[0]) if delta[0] else Fraction(-D * r, delta[1])
        require(w > 0 and w * delta[0] == D * f and w * delta[1] == -D * r, f"Fourier law on edge {no}")
        weights.append(w)
        for s, j in enumerate([f, r]):
            div[a][s] += j
            div[b][s] -= j
    reachable = {0}
    for _ in pts:
        reachable |= {v for u in reachable for v in adj[u]}
    require(len(reachable) == n, "disconnected")
    require(all(q == [0, 0] for q in div[1:-1]), "interior Kirchhoff violation")
    F, R = div[0]
    require(
        integers(doc["totals"], 2) and [F, R] == doc["totals"] and div[-1] == [-F, -R] and F >= R > 0,
        "terminal balance",
    )
    return Fraction(F, R), weights


def controls(triangles, degree, n):
    """Identify shared Bernstein coefficients by their exact barycentric keys."""
    lookup = {((i, degree),): i for i in range(n)}
    for a, b, c in triangles:
        ids = {}
        for i in range(degree + 1):
            for j in range(degree - i + 1):
                key = tuple(sorted((v, w) for v, w in ((a, degree - i - j), (b, i), (c, j)) if w))
                ids[i, j] = lookup.setdefault(key, len(lookup))
        yield (
            [
                (ids[i, j], ids[i + 1, j], ids[i, j + 1])
                for i in range(degree)
                for j in range(degree - i)
            ],
            len(lookup),
        )


def band_index(values, breaks):
    lo, hi = min(values), max(values)
    matches = [i for i, (a, b) in enumerate(zip(breaks, breaks[1:])) if a <= lo < hi <= b]
    require(len(matches) == 1, "triangle crosses a material threshold or is degenerate")
    return matches[0]


def mesh(doc):
    bands = doc["bands"]
    check_data(bands)
    D, pts, tri = doc["scale"], doc["points"], doc["faces"]
    require(type(D) is int and D > 0, "invalid coordinate denominator")
    L = bands[-1] * D
    require(
        len(pts) >= 4 and all(integers(p, 2) and min(p) >= 0 and max(p) <= L for p in pts), "bad point"
    )
    require(len(set(map(tuple, pts))) == len(pts), "coincident vertices")
    require(
        all(integers(t, 3) and min(t) >= 0 and max(t) < len(pts) for t in tri), "out-of-range index"
    )
    boundary = Counter()
    sides = [[], [], [], []]
    for i, (x, y) in enumerate(pts):
        if y == 0:
            sides[0].append((x, i))
        if x == L:
            sides[1].append((y, i))
        if y == L:
            sides[2].append((-x, i))
        if x == 0:
            sides[3].append((-y, i))
    for side in sides:
        path = [i for t, i in sorted(side)]
        require(len(path) >= 2, "missing side")
        boundary.update(zip(path, path[1:]))
    area = 0
    used = Counter()
    for a, b, c in tri:
        x, y = pts[a]
        u, v = pts[b]
        s, t = pts[c]
        det = (u - x) * (t - y) - (s - x) * (v - y)
        require(det > 0, "clockwise or collapsed face")
        area += det
        used.update(((a, b), (b, c), (c, a)))
    require(all(n == 1 for n in used.values()), "duplicate oriented edge")
    require({v for e in used for v in e} == set(range(len(pts))), "unused vertex")
    exposed = Counter(e for e in used if (e[1], e[0]) not in used)
    require(exposed == boundary, "unpaired edge or wrong outer boundary")
    require(area == 2 * L * L, "area mismatch")
    require(all([x, y] in pts for x in (0, L) for y in (0, L)), "missing corner")
    # Positive orientation and exact cancellation imply multiplicity one
    # off the edge set, by the winding number of the square.
    return pts.index([L, 0]), pts.index([0, L])


def check_upper(doc, visitor=None):
    h, c = mesh(doc)
    D, d = doc["scale"], doc["degree"]
    require(type(d) is int and 1 <= d <= 30, "unsupported polynomial degree")
    pts, T, U = doc["points"], doc["faces"], doc["controls"]
    require(all(integers(q, 2) for q in U) and len(U) >= len(pts), "control data")
    breaks = [b * D for b in doc["bands"]]
    tests = 0
    minimum = None
    for k, ((a, b, c0), (blocks, n)) in enumerate(zip(T, controls(T, d, len(pts)))):
        require(n <= len(U), "missing coefficients")
        i = band_index([pts[w][0] for w in (a, b, c0)], breaks)
        j = band_index([pts[w][1] for w in (a, b, c0)], breaks)
        x, y = pts[a]
        b1, b2 = pts[b][0] - x, pts[b][1] - y
        c1, c2 = pts[c0][0] - x, pts[c0][1] - y
        for u, v, w in blocks:
            f, g = U[u]
            dfb, dgb = U[v][0] - f, U[v][1] - g
            dfc, dgc = U[w][0] - f, U[w][1] - g
            # Common positive derivative factor d*D/det cancels.
            fx, fy = dfb * c2 - dfc * b2, dfc * b1 - dfb * c1
            gx, gy = dgb * c2 - dgc * b2, dgc * b1 - dgb * c1
            require(fx <= 0 and gy <= 0, f"diagonal on face {k}")
            for mat in K:
                p, q = mat[i], mat[j]
                slack = 4 * p * q * fx * gy - (p * fy + q * gx) ** 2
                require(slack >= 0, f"determinant on face {k}, block {u, v, w}, law {mat}")
                minimum = slack if minimum is None else min(slack, minimum)
                tests += 1
            if visitor is not None:
                visitor(k, i, j, fx, fy, gx, gy)
    require(n == len(U) and tests == 3 * len(T) * d * (d + 1) // 2, "coverage count")
    DF, DG = U[h][0] - U[c][0], U[h][1] - U[c][1]
    require(DG >= DF > 0, "terminal normalization")
    return Fraction(DG, DF), tests, minimum


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def verify(path):
    d = read(path)
    if "edges" in d:
        q, weights = check_lower(d)
        short = str(q) + " = " if q.numerator.bit_length() < 220 else ""
        print(
            f"{path.name}  LOWER  {short}{float(q):.12f}   {len(d['nodes'])} nodes, {len(weights)} edges"
        )
    else:
        q, tests, s = check_upper(d)
        print(
            f"{path.name}  UPPER  {q} = {float(q):.12f}   {len(d['faces'])} faces, degree {d['degree']}, {tests} PSD checks, min integer slack {s}"
        )
    return q


def summary_checks(q):
    for name, expected in {
        "bridge": Fraction(2888623, 643129),
        "equal_bridge": Fraction(8046202, 4108597),
        "fan": Fraction(3843973237532190, 854210260548691),
        "two_laws": Fraction(322, 107),
        "critical_upper": Fraction(1128079, 250000),
        "equal_upper": Fraction(306441, 156250),
        "critical_grid": Fraction(4529, 1000),
        "equal_grid": Fraction(1963, 1000),
        "critical_linear": Fraction(4527, 1000),
        "equal_linear": Fraction(9813, 5000),
    }.items():
        require(q[name] == expected, f"unexpected {name} result")
    for case, low, sp, prior in (
        ("critical", Fraction(45061974, 10**7), 4, Fraction(8093408603, 1246125000)),
        ("equal", Fraction(19608977, 10**7), Fraction(43, 22), Fraction(22903144597, 9999990000)),
    ):
        require(
            sp
            < low
            < q[case + "_ladder"]
            < q[case + "_upper"]
            < q[case + "_linear"]
            < q[case + "_grid"]
            < prior,
            f"enclosure {case}",
        )
        for tag in ("ladder", "grid", "linear", "upper"):
            doc = read(DATA / (case + "_" + tag + ".json"))
            require(
                tuple(doc["bands"]) == (CRITICAL if case == "critical" else EQUAL), "label mismatch"
            )
        print(
            f"{case}: {low} < optimum <= {q[case + '_upper']}. Relative width {(float(q[case + '_upper'] / low) - 1) * 100:.6f}%"
        )


if __name__ == "__main__":
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("paths", nargs="*", type=Path)
    paths = cmd.parse_args().paths
    if paths:
        for p in paths:
            verify(p)
    else:
        quantities = {p.stem: verify(p) for p in sorted(DATA.glob("*.json"))}
        summary_checks(quantities)
        print("PASS all bounds and thresholds")
