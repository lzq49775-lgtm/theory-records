"""Sharp series-parallel optimum for an interval of rod budgets.

Two materials, widths 3*n,1,...,1, outer conductivities 1/5 and 5 alternating.
An even shortage k between 0 and n admits an exact series witness. Giving the
network one extra rod preserves this optimum. Use --rods p to specify the
budget, where n <= 2*floor(p/2) <= 2*n. The graph column gives a proven upper
bound on any wiring under the same budget.
"""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from verify import require


def for_budget(n, p):
    require(
        type(n) is int and n > 0 and type(p) is int and n <= 2 * (p // 2) <= 2 * n,
        "budget outside the staircase",
    )
    return build(n, 2 * n - 2 * (p // 2), p)


def build(n, k, budget=None):
    require(type(n) is int and n > 0, "a positive number of outer bands is needed")
    require(type(k) is int and 0 <= k <= n and k % 2 == 0, "shortage must be even and between 0 and n")
    if budget is None:
        budget = 2 * n - k
    require(type(budget) is int and budget in (2 * n - k, 2 * n - k + 1), "invalid budget")
    T = Q(5, 2) - Q(3 * k, 4 * n)
    A = 3 * n
    points = [[(n - i) * T / 5, Q(A + i)] for i in range(n, 0, -1)]
    points.extend([[Q(A + j), 5 * (n - j) / T] for j in range(k, n + 1)])
    rods = [["U" if i % 2 else "V", Q(5)] for i in range(n, 1, -1)]
    rods.append(["U", 1 / (Q(A) + Q(1, 5) - 5 * (n - k) / T)])
    rods.extend([["V" if j % 2 else "U", T / 5] for j in range(k + 1, n + 1)])
    return {
        "n": n,
        "budget": budget,
        "missing": k,
        "rods": len(rods),
        "SP": str(T),
        "global_cap": str(Q(10 * n, 4 * n + max(0, 2 * n - budget))),
        "full_value": "5/2",
        "states": [list(map(str, p)) for p in points],
        "materials_and_weights": [[m, str(w)] for m, w in rods],
    }


def check(doc):
    n, k = doc["n"], doc["missing"]
    require(type(n) is int and type(k) is int and n > 0 and k % 2 == 0 and 0 <= k <= n, "parameters")
    A = 3 * n
    p = doc["budget"]
    require(type(p) is int and p in (2 * n - k, 2 * n - k + 1), "invalid budget")
    T = Q(doc["SP"])
    require(
        T == Q(5, 2) - Q(3 * k, 4 * n)
        and Q(doc["global_cap"]) == Q(10 * n, 4 * n + max(0, 2 * n - p))
        and Q(doc["full_value"]) == Q(5, 2),
        "formula",
    )
    require(1 < T <= Q(doc["global_cap"]) <= Q(5, 2), "order")
    pts = [(Q(x), Q(y)) for x, y in doc["states"]]
    wires = doc["materials_and_weights"]
    require(
        type(doc["rods"]) is int
        and len(pts) == len(wires) + 1
        and len(wires) == doc["rods"] == 2 * n - k,
        "size",
    )
    require(pts[0] == (0, 4 * n) and pts[-1] == (4 * n, 0), "terminals")

    def prim(label, t):
        return min(t, A) + sum(
            (Q(1, 5) if (j % 2 == 1) == (label == "U") else 5) * max(0, min(1, t - A - (j - 1)))
            for j in range(1, n + 1)
        )

    for (x, y), (X, Y), (m, v) in zip(pts, pts[1:], wires):
        w = Q(v)
        require(m in ("U", "V") and x < X and Y < y and w > 0, "rod or temperature order")
        require(w * (prim(m, X) - prim(m, x)) == T and w * (prim(m, y) - prim(m, Y)) == 1, "currents")
    return T


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--n", type=int, default=10, help="number of outer bands")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--rods", type=int, help="available rods, at most 2*n+1")
    mode.add_argument(
        "--missing", type=int, default=None, help="even shortage, default largest even <= n"
    )
    cli.add_argument("--output", type=Path, help="new JSON file for the chain")
    mode.add_argument("--check", type=Path, help="check an exported file")
    args = cli.parse_args()
    k = args.missing if args.missing is not None else args.n - args.n % 2
    if args.check:
        doc = json.loads(args.check.read_text(encoding="utf-8-sig"))
    elif args.rods is not None:
        doc = for_budget(args.n, args.rods)
    else:
        doc = build(args.n, k)
    check(doc)
    print(json.dumps(doc, indent=2))
    if args.output:
        with args.output.open("x", encoding="utf-8") as f:
            json.dump(doc, f, indent=2)
            f.write("\n")
