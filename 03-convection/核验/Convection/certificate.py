"""Standard-library certificate for the scalar optimum and finite-R splice.

All sign tests use fractions. The PDE, Volterra equation and the extremizing
profiles are proved in README.md, not verified by this script.
"""
from fractions import Fraction as Q


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def moments(s, d, order=20):
    """Lower and upper bounds on M_d(s), using terms 0 through order."""
    check(0 < s < 11 and d >= 0, "series domain")
    term = Q(1, (d + 1) * (d + 2))
    total = term
    for j in range(order):
        r = d + 4 * j
        term *= s * (r + 1) / ((r + 3) * (r + 5) * (r + 6))
        total += term
    n = d + 4 * order
    ratio = Q(11, (n + 5) * (n + 6))
    check(0 < ratio < 1, "tail comparison")
    return total, total + term * ratio / (1 - ratio)


def enclose(name, lo, hi, a, b, exponent=1):
    check(Q(a)**exponent < lo < hi < Q(b)**exponent, name)
    print(f"{a} < {name} < {b}")


def optimum():
    left = "10.69440228278080922530136"
    right = "10.69440228278080922530137"
    s0, s1 = map(Q, (left, right))
    check(s0 < s1 and s0 * moments(s0, 2)[1] < 1
          < s1 * moments(s1, 2)[0], "root bracket")
    print(f"{left} < sigma < {right}")
    a0, a1 = 1 / (2 * moments(s1, 0)[1]), 1 / (2 * moments(s0, 0)[0])
    k0, k1 = a0**4 / s1, a1**4 / s0
    c0, c1 = 9 * k0**3 / 2048, 9 * k1**3 / 2048  # tenth powers
    enclose("a", a0, a1, "0.88541638240716557299", "0.88541638240716557300")
    enclose("k", k0, k1, "0.05746900744038107442", "0.05746900744038107443")
    enclose("C", c0, c1, "0.24667285741440480650", "0.24667285741440480651", 10)
    old = 9 * Q(8282169, 144100000)**3 / 2048
    check((1 - Q("0.003206") / 100)**10 * old < c0 < c1
          < (1 - Q("0.003205") / 100)**10 * old, "percentage")
    print("0.003205% < relative decrease in C < 0.003206%")
    h = Q(2, 7)
    check(a1 < Q(9, 10) and Q(3, 4)**3 / 96 == Q(9, 2048), "width and scale")
    check(96 / h**3 == 4116 and 21 * 14**2 == 4116, "cap")
    check(21 * k1 / 8 * 4116 < 625, "N cap")
    scale = Q(331, 10)
    check(1 < c0 * scale**4, "contradiction scale")
    check(7 * k1 / 8 * scale < Q(5, 3), "first coefficient")
    check((k1 / 8)**2 / 21 * scale**3 < Q(9, 100), "second coefficient")
    check(Q(9, 5)**10 < c0 * 150**4, "low N")
    check(Q(4, 27) < Q(1, 4) and Q(23, 4) * 3**4 > 150, "shifted low N")
    # 32/(9-4q) - 3/(1-q) has numerator 5-20q.
    check(5 - 20 * Q(4, 27) > 0, "effective R comparison")
    check(1 - 2 * a1 / 3 > Q(2, 5) and 5 * a1 / 9 < Q(1, 2),
          "middle interval geometry")
    check(Q(1, 2) * Q(5, 4) * Q(4, 3) == Q(5, 6), "trace product")
    check(3 / (4 * a0) < 1 and (4 * a1 / 3)**2 * Q(5, 6) < Q(11, 10)**2,
          "middle dissipation")
    check(c1 < Q(1, 4)**10 and Q(27, 4) * 3**4 > Q(3, 2)**10,
          "N/sqrt(R) < 1/6")
    check((Q(1, 6) + Q(11, 10))**(-2) == Q(15, 19)**2 > Q(3, 5),
          "lower bound on eta")
    check(9 - 60 * Q(1, 36) > 0, "R minus N squared")
    R = 10**10
    n0, n1 = Q("2466.12837"), Q("2466.12838")
    check(16 < n0 < n1 and n1**2 < R, "example on the N^2 branch")
    check(n0**10 < c0 * (R - n0**2)**4
          and n1**10 > c1 * (R - n1**2)**4, "implicit-root bracket")
    print("R = 10^10: 2466.12837 < implicit upper bound < 2466.12838")


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def negative_remainder(a, b):
    r = a.copy()
    while len(r) >= len(b):
        shift, ratio = len(r) - len(b), r[-1] / b[-1]
        for i, coeff in enumerate(b):
            r[shift + i] -= ratio * coeff
        trim(r)
    return [-t for t in r]


def sturm():
    # p = 100(3x^3 - 5x^2 + 5)^2 - 81 x^5(x^2-1) - 1.
    r = [5, 0, -5, 3]
    p = [Q(0)] * 8
    for i, u in enumerate(r):
        for j, v in enumerate(r):
            p[i + j] += 100 * u * v
    p[0] -= 1
    p[5] += 81
    p[7] -= 81
    seq = [p, [i * v for i, v in enumerate(p) if i]]
    while len(seq[-1]) > 1:
        seq.append(negative_remainder(seq[-2], seq[-1]))
    check(len(seq[-1]) == 1, "no repeated roots")

    def variations(x):
        values = [sum(v * x**j for j, v in enumerate(poly)) for poly in seq]
        check(values[0] > 0, "positive endpoints")
        signs = "".join("+" if v > 0 else "-" for v in values if v)
        count = sum(a != b for a, b in zip(signs, signs[1:]))
        print(f"Sturm at {x}: {signs}, changes = {count}")
        return count

    check(variations(1) == variations(5), "no cap polynomial roots on [1,5]")


if __name__ == "__main__":
    optimum()
    sturm()
    print("All exact rational checks passed.")
