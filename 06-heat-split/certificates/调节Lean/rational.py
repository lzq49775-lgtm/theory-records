"""Compute the largest decimal step passing Adjust.Safe on the chosen grid.

All comparisons use fractions. This sufficient test only needs upper bounds
on k and the signed AMTD proposal argument k*(1-1/s). No exponential,
logarithm or special function evaluation is needed.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path


def scale(k):
    return k * (k + 1) / (k + 2)


def endpoints(k, d, a):
    if not (0 < d <= min(k, 2) and 0 < a < 1):
        raise ValueError("Expected 0 < d <= min(K,2) and 0 < alpha < 1.")
    beta = (1 - a) / a
    cap = k * d * a / (k - (1 - a) * d)
    return beta * (6 - d) - 2 * scale(d), beta * (6 - cap) - 2 * scale(k)


def grid(k, band, digits):
    k, band = Q(k), Q(band)
    if not (k > 0 and 0 < band <= 2 and digits >= 1):
        raise ValueError("Expected K > 0, 0 < band <= 2 and positive digits.")
    d = min(band, k)
    direct = (6 - d) / (6 - d + 2 * scale(k))
    if min(endpoints(k, d, direct)) < 0:
        raise ArithmeticError("Explicit formula did not satisfy Safe.")
    step = 10 ** digits
    lo, hi = 0, step
    # Both left-hand margins decrease strictly on (0,1).
    while hi - lo > 1:
        m = (lo + hi) // 2
        if min(endpoints(k, d, Q(m, step))) >= 0:
            lo = m
        else:
            hi = m
    if lo == 0:
        raise ValueError("Grid too coarse. Increase --digits or use the exact direct fraction.")
    margins = endpoints(k, d, Q(lo, step))
    if min(margins) < 0 or (hi < step and min(endpoints(k, d, Q(hi, step))) >= 0):
        raise ArithmeticError("Failed endpoint recheck.")
    return d, direct, "0." + str(lo).zfill(digits), margins


def table(values, bands, digits):
    report = ["K    band  d     direct     alpha (Safe lower endpoint)"]
    for band in bands:
        for k in values:
            d, direct, decimal, _ = grid(k, band, digits)
            report.append(f"{str(k):>4} {str(band):>6} {str(d):>5} {str(direct):>10}   {decimal}")
    report.append("PASS. All chosen steps pass both rational inequalities.")
    report.append("The next grid point fails Safe or equals 1. This does not prove sharpness.")
    return "\n".join(report)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="*", type=Q)
    parser.add_argument("--band", type=Q)
    parser.add_argument("--digits", type=int, default=6)
    parser.add_argument("--log", action="store_true", help="save adjacent rational.txt")
    args = parser.parse_args()
    output = table(args.k or list(map(Q, ["1/2", "1", "2", "4", "7", "10"])),
                   [args.band] if args.band is not None else [Q(2), Q(1, 3), Q(27, 100)],
                   args.digits)
    print(output)
    if args.log:
        Path(__file__).with_suffix(".txt").write_text(output + "\n", encoding="utf-8", newline="\n")
