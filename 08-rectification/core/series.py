"""Exact optimum of series-parallel Fourier networks with rational material data.

The inputs are positive band widths and one vector of conductivities per law.
Rational values are integers or quoted decimal / fraction strings. No external
solver, floating point, tolerance or search horizon is needed.
"""

from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path
import argparse
import json
from verify import require


def number(z):
    require(type(z) in (int, str), "use integers or quoted rational numbers")
    return Q(z)


def parse(doc):
    widths, laws = doc["widths"], doc["laws"]
    require(type(widths) is list and len(widths) > 0, "no bands")
    require(type(laws) is dict and len(laws) > 0, "no materials")
    w = [number(x) for x in widths]
    require(all(x > 0 for x in w), "nonpositive width")
    k = {}
    for label, vector in laws.items():
        require(
            type(label) is str and label and type(vector) is list and len(vector) == len(w),
            "bad material table",
        )
        k[label] = tuple(number(z) for z in vector)
        require(all(x > 0 for x in k[label]), "nonpositive conductivity")
    return list(accumulate(w, initial=Q(0))), k


def shoot(b, A, R):
    """Return sign(R-S) and the cells traversed up to the first exit."""
    require(R > 0, "positive ratio needed")
    m = len(b) - 1
    i, j = 0, m - 1
    x, y = b[0], b[-1]
    path = []
    while i < m and j >= 0:
        dx = min(b[i + 1] - x, R * (y - b[j]) / A[i][j])
        x1, y1 = x + dx, y - dx * A[i][j] / R
        path.append((i, j, x, y, x1, y1))
        if x1 == b[i + 1]:
            i += 1
        if y1 == b[j]:
            j -= 1
        x, y = x1, y1
    return int(i == m) - int(j < 0), path


def optimum(b, A):
    """Find the unique root using at most 2m-1 rational test shots.

    Write z=R*(L-y). At an already determined crossing let x=c+dR and
    z=e+fR. Compare the two possible next grid events at the exact root
    of A[i][j]*(b[i+1]-x)+z-R*(L-b[j])=0. This expression decreases
    strictly with R. A trial shot resolves that comparison at the actual
    optimum, even when the trial shot follows another cell sequence.
    """
    m = len(b) - 1
    i, j = 0, m - 1
    c = d = e = f = Q(0)
    while i < m and j >= 0:
        a, X, Z = A[i][j], b[i + 1], b[-1] - b[j]
        require(c <= b[i] and d >= 0 and e >= 0 and f <= b[-1] - b[j + 1], "affine invariants")
        test = (a * (X - c) + e) / (Z - f + a * d)
        sign, path = shoot(b, A, test)
        if sign == 0:
            return test, path
        if sign < 0:  # At S the vertical line x=X comes first.
            e, f = e + a * (X - c), f - a * d
            c, d = X, Q(0)
            i += 1
        else:  # The horizontal line z=Z*R comes first.
            c, d = c - e / a, d + (Z - f) / a
            e, f = Q(0), Z
            j -= 1
    raise ArithmeticError("missed the last corner")


def group(options):
    """Longest feasible prefix for a partition into common-label runs."""
    start, available = 0, options[0]
    for r, labels in enumerate(options[1:], 1):
        if available & labels:
            available = available & labels
        else:
            yield start, r, min(available)
            start, available = r, labels
    yield start, len(options), min(available)


def solve(doc):
    b, k = parse(doc)
    I = range(len(b) - 1)
    A = [[max(row[i] / row[j] for row in k.values()) for j in I] for i in I]
    R, path = optimum(b, A)
    active = [{name for name, row in k.items() if row[i] == A[i][j] * row[j]} for i, j, *_ in path]
    anchors = [{a for a in I if A[i][a] * A[a][j] == A[i][j]} for i, j, *_ in path]
    points = [[str(b[0]), str(b[-1])]] + [[str(X), str(Y)] for *_, X, Y in path]
    rods = []
    for first, after, label in group(active):
        drop = sum(k[label][j] * (y - Y) for i, j, x, y, X, Y in path[first:after])
        rods.append([first, after, label, str(1 / drop)])
    strips = [list(g) for g in group(anchors)]
    out = {
        "S": str(R),
        "points": points,
        "rods": rods,
        "strips": strips,
        "network_upper": str(len(strips) * R),
    }
    certify(doc, out)
    return out


def certify(doc, witness):
    """Check a proposed answer without using the shooting routine.

    Check the upper comparison on every material and every interval,
    integrate each full rod, and verify all strip identities in Section 5.
    """
    b, k = parse(doc)
    m, L = len(b) - 1, b[-1]
    R = number(witness["S"])
    points = [(number(x), number(y)) for x, y in witness["points"]]
    require(
        1 <= R and 2 <= len(points) <= 2 * m and points[0] == (0, L) and points[-1] == (L, 0),
        "bad endpoints or ratio",
    )

    def integral(row, x, X):
        return sum(a * max(Q(0), min(X, h) - max(x, l)) for l, h, a in zip(b, b[1:], row))

    def cell(x, X):
        require(0 <= x < X <= L, "path order or range")
        for i, (l, h) in enumerate(zip(b, b[1:])):
            if l <= x < X <= h:
                return i
        raise ValueError("unsplit breakpoint")

    # A second method for the fewest rods. For each possible last material
    # retain the shortest run count among all saturated assignments so far.
    best = {}
    for (x, y), (X, Y) in zip(points, points[1:]):
        i, j = cell(x, X), cell(Y, y)
        gaps = {name: R * row[j] * (y - Y) - row[i] * (X - x) for name, row in k.items()}
        require(min(gaps.values()) >= 0, "comparison violated")
        require(min(gaps.values()) == 0, "no saturated material")
        extend = min(best.values(), default=0) + 1
        best = {label: min(extend, best.get(label, extend)) for label, gap in gaps.items() if gap == 0}

    def intervals(groups):
        prev = 0
        for first, after, *extra in groups:
            require(
                type(first) is int and type(after) is int and prev == first < after < len(points),
                "broken partition",
            )
            prev = after
            yield (*points[first], *points[after], extra)
        require(prev == len(points) - 1, "incomplete partition")

    for x, y, X, Y, extra in intervals(witness["rods"]):
        label, v = extra
        w = number(v)
        require(
            label in k
            and w > 0
            and w * integral(k[label], x, X) == R
            and w * integral(k[label], Y, y) == 1,
            "incorrect rod",
        )

    require(len(witness["rods"]) == min(best.values()) <= max(1, 2 * (m - 1)), "nonminimal rod count")
    strips = witness["strips"]
    for x, y, X, Y, extra in intervals(strips):
        (a,) = extra
        require(type(a) is int and 0 <= a < m, "unknown anchor")
        high = [max(row[i] / row[a] for row in k.values()) for i in range(m)]
        low = [min(row[i] / row[a] for row in k.values()) for i in range(m)]
        require(integral(high, x, X) == R * integral(low, Y, y), "strip identity")
    require(
        len(strips) <= 2 * ((m - 1) // 2) + 1 and number(witness["network_upper"]) == R * len(strips),
        "strip bound",
    )
    return R


def load(path):
    return json.loads(path.read_text(encoding="utf-8-sig"), parse_float=str)


if __name__ == "__main__":
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument(
        "table", type=Path, nargs="?", default=Path(__file__).parent / "examples" / "critical.json"
    )
    group_args = cmd.add_mutually_exclusive_group()
    group_args.add_argument("--check", type=Path, help="independently verify an existing solution")
    group_args.add_argument("--output", type=Path, help="write a new certificate")
    args = cmd.parse_args()
    table = load(args.table)
    result = load(args.check) if args.check else solve(table)
    certify(table, result)
    text = json.dumps(result, ensure_ascii=False, indent=2)
    if args.output:
        with args.output.open("x", encoding="utf-8") as f:
            f.write(text + "\n")
    print(text)
