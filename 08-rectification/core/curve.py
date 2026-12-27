"""Exact best rectification with an arbitrary positive rod budget.

Two passive Fourier materials, widths 23*n,3,...,3. The common first
conductivity is 1. On outer bands U takes 1/3,3,1/3,... and V the reverse.
With --smooth the outer widths are 1 and the high conductivity on a band
is 1+240*t^2*(1-t)^2 in the local coordinate t, the low one is 1.
Theorems Wide.exact_curve and Quintic.exact_curve cover all finite graphs.
This program constructs a chain, checks both currents on each rod, and
recalculates the upper bound independently from the two material counts.
"""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from series import number
from verify import require


def validate(n, p):
    require(type(n) is int and n >= 1, "n must be a positive integer")
    require(type(p) is int and p >= 1, "budget must be a positive integer")


def optimum(n, p):
    validate(n, p)
    return 1 + Q(min(p // 2, n), 3 * n + max(0, (n - p + 1) // 2))


def table(n):
    validate(n, 1)
    return {
        "widths": [23 * n] + [3] * n,
        "laws": {
            name: [1] + ["1/3" if i % 2 == j else 3 for i in range(n)]
            for j, name in enumerate(("U", "V"))
        },
    }


def count_bound(n, p):
    """Maximize the pre-rounding count bound for the independent check.

    Setting aside unused slots cannot hurt either count. For 2n or more
    slots the global envelope suffices. No topology enumeration is needed.
    """
    validate(n, p)
    if p >= 2 * n:
        return Q(4, 3)
    best = Q(1)
    Ku = 24 * n + 8 * (n // 2)
    Kv = 24 * n + 8 * ((n + 1) // 2)
    for U in range(p + 1):
        V = p - U
        floor = max(24 * n, Ku - 8 * V, Kv - 8 * U)
        best = max(best, 1 + Q(8 * min(U, V), floor))
    return best


def primitive(n, m, x):
    """Integrate directly in pairs of alternating equal-width bands."""
    a = 23 * n
    if x <= a:
        return x
    q, r = divmod(x - a, 6)
    first, second = (Q(1, 3), 3) if m == "U" else (3, Q(1, 3))
    return a + 10 * q + first * min(3, r) + second * max(0, r - 3)


def smooth_primitive(n, m, x):
    """Exact integral of the smooth law, including a partially traversed band."""
    a = 23 * n
    if x <= a:
        return x
    i, t = divmod(x - a, 1)
    high_count = i // 2 if m == "U" else (i + 1) // 2
    high_here = (i % 2 == 1) == (m == "U")
    ramp = t**3 * (10 - 15 * t + 6 * t**2)
    return x + 8 * high_count + (8 * ramp if high_here else 0)


def build(n, p, smooth=False):
    T = optimum(n, p)
    a = 23 * n
    width = 1 if smooth else 3

    def low(i):
        return "U" if i % 2 else "V"

    l = n + 1 - p if p <= n else 1
    nodes = [[(n - i) * T, Q(a + width * i)] for i in range(n, l - 1, -1)]
    links = [[low(i), 1] for i in range(n, l, -1)]
    if p <= n:
        nodes.append([Q(a + width * n), Q(0)])
        links.append([low(l), Q(1, a + l + 8 * (l // 2))])
    else:
        k = 2 * n - 2 * min(n, p // 2)
        nodes.extend([[Q(a + width * i), 9 * (n - i) / T] for i in range(k, n + 1)])
        links.append(["U", 1 / (a + 1 - 9 * (n - k) / T)])
        links.extend([["V" if i % 2 else "U", T / 9] for i in range(k + 1, n + 1)])
    return {
        "law": "smooth" if smooth else "step",
        "n": n,
        "budget": p,
        "rods": len(links),
        "ratio": str(T),
        "relative_loss": str(1 - T * Q(3, 4)),
        "states": [list(map(str, z)) for z in nodes],
        "materials_and_weights": [[m, str(w)] for m, w in links],
    }


def check(doc):
    n, p = doc["n"], doc["budget"]
    validate(n, p)
    T = number(doc["ratio"])
    require(T == count_bound(n, p) == optimum(n, p), "count bound or closed formula")
    require(number(doc["relative_loss"]) == 1 - T * Q(3, 4), "relative loss")
    pts = [(number(x), number(y)) for x, y in doc["states"]]
    links = doc["materials_and_weights"]
    require(
        type(doc["rods"]) is int and 1 <= len(links) == doc["rods"] <= p and len(pts) == len(links) + 1,
        "rod budget",
    )
    require(doc["law"] in ("smooth", "step"), "material family")
    smooth = doc["law"] == "smooth"
    top = (24 if smooth else 26) * n
    integral = smooth_primitive if smooth else primitive
    require(pts[0] == (0, top) and pts[-1] == (top, 0), "terminal states")
    total = Q(0)
    for i, ((x, y), (X, Y), (m, s)) in enumerate(zip(pts, pts[1:], links)):
        w = number(s)
        require(
            m in {"U", "V"} and 0 < w and x < X and Y < y, f"geometry or temperature order at rod {i}"
        )
        require(
            w * (integral(n, m, X) - integral(n, m, x)) == T
            and w * (integral(n, m, y) - integral(n, m, Y)) == 1,
            f"wrong currents at rod {i}",
        )
        total += 1 / w
    # The auxiliary unit current is one on every chosen chain link.
    require(total == 24 * n + 8 * max(0, (n + 1 - p) // 2), "unit resistance")
    return T


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, help="number of outer bands (default 4)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--rods", type=int, help="maximum number of rods (default n)")
    mode.add_argument("--curve", action="store_true", help="verify and display budgets 1 through 2*n+1")
    mode.add_argument("--check", type=Path, help="verify a saved JSON witness")
    parser.add_argument("--output", type=Path, help="write a NEW witness JSON file")
    parser.add_argument("--smooth", action="store_true", help="use continuously differentiable laws")
    parser.add_argument("--table", type=Path, help="export a NEW input for series.py")
    args = parser.parse_args()
    n = args.n if args.n is not None else 4
    if args.smooth and args.table:
        parser.error("series.py accepts step tables only")
    if args.curve:
        if args.output:
            parser.error("--output exports one chain, use --rods to select a budget")
        validate(n, 1)
        print("budget   used     ratio    relative loss")
        for p in range(1, 2 * n + 2):
            doc = build(n, p, args.smooth)
            check(doc)
            print(f"{p:6d} {doc['rods']:6d} {doc['ratio']:>9} {doc['relative_loss']:>16}")
        print(f"PASS every budget from 1 to {2 * n + 1} for n={n}")
    else:
        if args.check:
            doc = json.loads(args.check.read_text(encoding="utf-8-sig"))
            if args.n is not None:
                require(args.n == doc["n"], "different library")
            n = doc["n"]
            require(not args.smooth or doc["law"] == "smooth", "non-smooth file")
            require(not args.table or doc["law"] == "step", "series.py accepts step tables only")
        else:
            doc = build(n, args.rods if args.rods is not None else n, args.smooth)
        check(doc)
        print(json.dumps(doc, indent=2))
    for dest, value in [(args.output, doc), (args.table, table(n) if args.table else None)]:
        if dest:
            with dest.open("x", encoding="utf-8") as fp:
                json.dump(value, fp, indent=2)
                fp.write("\n")


if __name__ == "__main__":
    main()
