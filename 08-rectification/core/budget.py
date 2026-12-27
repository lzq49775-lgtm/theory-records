"""Two materials forcing 2n rods, with a strict bound below that budget.

By default use the four-band example in the paper. Use integers or fractions
for R and c. Only the standard library is used. A common temperature scaling
makes each of the last n bands have unit width.
"""

from fractions import Fraction as Q
import argparse
import json
from pathlib import Path
from series import solve, certify
from verify import require


def experiment(n, R, c, missing=1):
    require(type(n) is int and n >= 1, "n must be a positive integer")
    require(type(missing) is int and 1 <= missing < 2 * n, "specify a rod limit from 1 through 2*n-1")
    R, c = Q(R), Q(c)
    require(min(R, c) > 1, "R and c must exceed one")
    a = R * c
    A = n * (R * c * c - 1) / (c * (R - 1))
    table = {
        "widths": [str(A)] + [1] * n,
        "laws": {
            label: [1] + [str(a if j % 2 == i else 1 / a) for j in range(1, n + 1)]
            for i, label in enumerate(("U", "V"))
        },
    }
    result = solve(table)
    require(certify(table, result) == R and len(result["rods"]) == 2 * n, "series optimum")
    require(Q(result["network_upper"]) == R, "common anchor bound")
    M = A + a * n
    require(M == R * (A + Q(n) / a), "integral ratio")
    H = R * (A - c * n)
    require(0 < H < A, "temperature margin")
    terms = [H**2 / A, missing * (a - 1 / a) / 2, missing * R * (1 - 1 / a)]
    K = min(terms)
    cap = R * M / (M + K)
    require(1 <= cap < R, "short-network cap")
    return (
        table,
        result,
        {
            "bands": n + 1,
            "full_rods": 2 * n,
            "S": str(R),
            "G": str(R),
            "missing": missing,
            "max_short_rods": 2 * n - missing,
            "short_upper": str(cap),
            "relative_loss_at_least": str(1 - cap / R),
            "M": str(M),
            "H": str(H),
            "kappa_terms": list(map(str, terms)),
            "kappa": str(K),
            "conductivity_span_upper": str(a * a),
        },
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--n", type=int, default=3, help="number of outer bands")
    cli.add_argument("--R", type=Q, default=Q(8, 3), help="desired optimum (>1)")
    cli.add_argument("--c", type=Q, default=Q(3, 2), help="slope on the first and last flank (>1)")
    cli.add_argument("--rods", type=int, help="compare with at most this many rods (default 2*n-1)")
    cli.add_argument("--table", type=Path, help="export material input for series.py")
    cli.add_argument("--design", type=Path, help="export the corresponding optimal chain")
    args = cli.parse_args()
    table, sol, answer = experiment(
        args.n, args.R, args.c, 1 if args.rods is None else 2 * args.n - args.rods
    )
    for data, target in [(table, args.table), (sol, args.design)]:
        if target:
            with target.open("x", encoding="utf-8") as out:
                json.dump(data, out, indent=2)
                out.write("\n")
    print(json.dumps(answer, indent=2))
