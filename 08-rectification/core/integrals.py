"""Exact finite-rod optimum for user-specified alternating Fourier laws.

Read two positive step or continuous piecewise linear rows on a shared grid.
The optional list "ends" groups grid cells into bands. The initial band must
have a common constant conductivity. The remaining bands must alternate their
low labels and share one low and one high integral. Section 12, Theorem 6
gives the sufficient width condition and the optimum for all finite graphs.
"""

import argparse
import json
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import accumulate
from pathlib import Path

from series import load, number
from verify import require


class Profile:
    def __init__(self, doc):
        widths = doc["widths"]
        laws = doc["laws"]
        mode = doc.get("interpolation", "step")
        require(mode in ("step", "linear"), "expected step or linear interpolation")
        require(type(widths) is list and len(widths) >= 2, "need two or more grid cells")
        w = list(map(number, widths))
        require(min(w) > 0, "nonpositive width")
        self.grid = list(accumulate(w, initial=Q(0)))
        cells = len(w)
        require(type(laws) is dict and len(laws) == 2, "expected exactly two materials")
        self.values = {}
        self.sums = {}
        for name, row in laws.items():
            require(
                type(name) is str
                and name
                and type(row) is list
                and len(row) == cells + (mode == "linear"),
                "bad conductivity row",
            )
            k = list(map(number, row))
            require(min(k) > 0, "nonpositive conductivity")
            vals = [(v, k[i + 1] if mode == "linear" else v) for i, v in enumerate(k[:cells])]
            self.values[name] = vals
            self.sums[name] = list(
                accumulate(((x + y) * h / 2 for (x, y), h in zip(vals, w)), initial=Q(0))
            )
        ends = doc.get("ends", list(range(1, cells + 1)))
        require(
            type(ends) is list
            and len(ends) >= 2
            and all(type(i) is int for i in ends)
            and ends[-1] == cells
            and all(a < b for a, b in zip([0] + ends, ends)),
            "invalid band ends",
        )
        self.n = len(ends) - 1
        self.cut = [self.grid[i] for i in ends]
        self.k0 = self.values[next(iter(laws))][0][0]
        require(
            all(c == (self.k0, self.k0) for m in laws for c in self.values[m][: ends[0]]),
            "the first band needs a common constant conductivity",
        )
        # Use the physical integral across the common band. Dividing all
        # conductivities by k0 gives the unit common law in Theorem 6.
        # This common factor cancels in the ratio and the width condition.
        self.A = self.k0 * self.cut[0]
        first = ends[0]
        for i, last in enumerate(ends[1:], 1):
            masses = {m: v[last] - v[first] for m, v in self.sums.items()}
            low, high = sorted(laws, key=masses.get)
            if i == 1:
                self.U, self.V = low, high
                self.low = masses[low]
                self.D = masses[high] - self.low
                require(self.D > 0, "equal high and low integrals")
            require(
                low == self.label(i) and masses[low] == self.low and masses[high] == self.low + self.D,
                f"wrong order or integrals in outer band {i}",
            )
            require(
                all(
                    x <= y
                    for j in range(first, last)
                    for x, y in zip(self.values[low][j], self.values[high][j])
                ),
                f"conductivity rows cross in outer band {i}",
            )
            first = last
        require(
            2 * self.A > self.n * (2 * self.low + 5 * self.D),
            "width condition of Theorem 6 is not met. This test gives no conclusion",
        )
        self.B = self.A + self.n * self.low

    def label(self, i):
        return self.U if i % 2 else self.V

    def K(self, m, x):
        """Primitive in original units, including partial trapezoids."""
        require(m in self.values and 0 <= x <= self.cut[-1], "invalid material or temperature")
        j = min(len(self.grid) - 2, bisect_right(self.grid, x) - 1)
        k0, k1 = self.values[m][j]
        h = x - self.grid[j]
        return self.sums[m][j] + h * k0 + h * h * (k1 - k0) / (2 * (self.grid[j + 1] - self.grid[j]))

    def optimum(self, p):
        require(type(p) is int and p > 0, "a positive rod budget is required")
        j = min(p // 2, self.n)
        s = max(0, (self.n - p + 1) // 2)
        return 1 + self.D * j / (self.B + self.D * s)

    def count_bound(self, p):
        """Optimise the two count inequalities before rounding to j and s."""
        if p >= 2 * self.n:
            return 1 + self.n * self.D / self.B
        u, v = self.sums[self.U][-1], self.sums[self.V][-1]
        return max(
            1 + self.D * min(q, p - q) / max(self.B, u - self.D * (p - q), v - self.D * q)
            for q in range(p + 1)
        )

    def build(self, p):
        t = self.optimum(p)
        n = self.n
        a = max(1, n + 1 - p)
        pts = [((n - i) * t * self.low / self.k0, self.cut[i]) for i in range(n, a - 1, -1)]
        mats = [self.label(i) for i in range(n, a - 1, -1)]
        if p <= n:
            pts.append((self.cut[-1], Q(0)))
        else:
            k = 2 * n - 2 * min(p // 2, n)
            pts.extend(
                (self.cut[i], (n - i) * (self.low + self.D) / (t * self.k0)) for i in range(k, n + 1)
            )
            mats.extend(self.label(i + 1) for i in range(k + 1, n + 1))
        links = [
            [m, str(1 / (self.K(m, y) - self.K(m, Y)))] for (_, y), (_, Y), m in zip(pts, pts[1:], mats)
        ]
        return {
            "budget": p,
            "rods": len(links),
            "ratio": str(t),
            "states": [list(map(str, row)) for row in pts],
            "materials_and_weights": links,
        }

    def check(self, doc):
        p = doc["budget"]
        t = self.optimum(p)
        require(t == self.count_bound(p) == number(doc["ratio"]), "incorrect optimum")
        pts = [(number(x), number(y)) for x, y in doc["states"]]
        rods = doc["materials_and_weights"]
        require(
            type(doc["rods"]) is int and 1 <= doc["rods"] == len(rods) == len(pts) - 1 <= p,
            "invalid rod count",
        )
        require(pts[0] == (0, self.cut[-1]) and pts[-1] == (self.cut[-1], 0), "incorrect terminals")
        for i, ((x, y), (X, Y), (m, weight)) in enumerate(zip(pts, pts[1:], rods)):
            w = number(weight)
            require(x < X and Y < y and w > 0 and m in self.values, f"invalid link {i}")
            require(
                w * (self.K(m, X) - self.K(m, x)) == t and w * (self.K(m, y) - self.K(m, Y)) == 1,
                f"incorrect currents on link {i}",
            )
        return t


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("table", type=Path)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--rods", type=int, help="maximum number of rods")
    mode.add_argument("--curve", action="store_true", help="check every budget up to saturation")
    mode.add_argument("--check", type=Path, help="verify a saved chain for this table")
    cli.add_argument("--output", type=Path, help="write a new chain JSON file")
    args = cli.parse_args()
    if args.output and args.rods is None:
        cli.error("use --output with --rods")
    table = Profile(load(args.table))
    if args.curve:
        print("budget   used      ratio")
        for p in range(1, 2 * table.n + 1):
            chain = table.build(p)
            t = table.check(chain)
            print(f"{p:6d} {chain['rods']:6d} {t!s:>10}")
        print(f"PASS budgets 1 to {2 * table.n}. All larger budgets give {t}.")
    else:
        chain = load(args.check) if args.check else table.build(args.rods)
        table.check(chain)
        text = json.dumps(chain, ensure_ascii=False, indent=2)
        if args.output:
            with args.output.open("x", encoding="utf-8") as f:
                f.write(text + "\n")
        print(text)


if __name__ == "__main__":
    main()
