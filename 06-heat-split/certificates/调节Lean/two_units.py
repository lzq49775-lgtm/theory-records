"""Exact checks for two two-unit examples at alpha = 0.322.
Python 3.10+ and the standard library. No binary floating point.
"""
from fractions import Fraction as Q
from argparse import ArgumentParser
from pathlib import Path

K = Q(7)
band = Q(1, 3)
step = Q(161, 500)
X = Q(6)
s = Q(10499, 10000)
t = 1 - (s - 1) / X


def require(ok):
    if not ok:
        raise ArithmeticError("Interval or physical check failed.")


def arg(w):
    return K * (1 - 1 / w)


def ratio(w):
    return 2 * K / (K + (K + 2) * w)


def am(w):
    return w * ratio(w)


def lm(w):
    """Enclose F_L via E(u) = sum u^j/(j+1)! and a geometric error bound."""
    u = arg(w)
    require(abs(u) <= band)
    term = total = Q(1)
    for n in range(1, 17):
        term *= u / (n + 1)
        total += term
    tail = abs(term * u) / 18 / (1 - abs(u) / 19)
    lo, hi = total - tail, total + tail
    require(0 < lo <= hi)
    result = K * lo / (1 + K * lo), K * hi / (1 + K * hi)
    require(0 < result[0] <= result[1] < min(w, 1))
    return result


def endpoints(a, b, digits=13):
    factor = 10**digits

    def fixed(n):
        x, y = divmod(abs(n), factor)
        return ("-" if n < 0 else "") + str(x) + "." + str(y).zfill(digits)

    return "[" + fixed(a * factor // 1) + ", " + fixed(-((-b * factor) // 1)) + "]"


def check():
    require(s + X * t == 1 + X and 0 < t < 1 < s)
    require(lm(Q(1)) == (am(Q(1)), am(Q(1))))
    for w in [Q(1), s, t]:
        require(abs(arg(w)) < band and 0 < am(w) < min(w, 1))
    receiver = lm(1 + step * (s - 1))
    donor = lm(1 + step * (t - 1))
    rows = [f"K = {K}, band = {band}, alpha = {step}, nominal rates (1, {X})",
            f"AMTD relative rates ({s}, {t}), signed arguments ({arg(s)}, {arg(t)})"]
    for label, H in [("Reversal", Q(851, 879)), ("AMTD optimum", (ratio(s)/ratio(t))**2)]:
        baseline = (1 + X * H) * am(Q(1))
        gain = am(s) + X * H * am(t) - baseline
        low, high = (receiver[i] + X * H * donor[i] - baseline for i in (0, 1))
        require(H > 0 and gain > 0 and low <= high < step * gain)
        if label == "Reversal":
            require(high < 0)
        else:
            require(H * ratio(t)**2 == ratio(s)**2 and low > 0)
        rows.extend([f"{label}. Hot inlets (1, {H})",
                     "  A gain " + endpoints(gain, gain),
                     "  L gain " + endpoints(low, high),
                     "  L gain - alpha * A gain " + endpoints(low - step*gain, high - step*gain)])
    rows.append("PASS. Exact signs, terminal gaps, band and optimum case marginal equality checked.")
    return "\n".join(rows)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--log", action="store_true")
    output = check()
    print(output)
    if parser.parse_args().log:
        Path(__file__).with_suffix(".txt").write_text(output + "\n", encoding="utf-8", newline="\n")
