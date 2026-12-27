"""Exact rational replay. Python 3 stdlib. This does not solve any PDE."""
from fractions import Fraction as Q
from math import comb
from decimal import Decimal, localcontext


def verify(test, message):
    if not test:
        raise ArithmeticError(message)


def polyproduct(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for j, u in enumerate(a):
        for i, v in enumerate(b):
            c[i + j] += u * v
    return c


def integral(a):
    return sum(Q(v, j + 1) for j, v in enumerate(a))


# A lower envelope for the Gram deficit. Check the determinant at both
# ends after dividing out x^2. It is affine in x^2.
D = lambda u: Q(4, 9) - Q(64, 81) * u
verify(D(0) > 0 and D(Q(9, 16)) == 0, "Gram determinant")
verify(Q(3, 2) * Q(3, 4) - Q(8, 27) * Q(3, 4)**3 == 1, "middle band")
verify(7 * Q(2, 7) / 4 == Q(1, 2), "band fits")
# int_0^1 t^j (-log t) dt = 1/(j+1)^2, int_0^1 (-log t)^2 dt = 2
verify(2 + 2*(-2 + Q(2, 4)) + integral([4, -8, 4]) == Q(1, 3), "log norm")

P = [1, 0, Q(-7, 3), Q(4, 3)]
B = [integral([0] + P), 0] + [-Q(p, j+2) for j, p in enumerate(P)]
a = 2*integral(P) - integral(polyproduct(P, P))
b = integral(polyproduct(B, B))
c = Q(9, 10)
k = 2*c**5*b / (2*c*a - 1)
verify((a, b, k) == (Q(656,945), Q(541,44550), Q(8282169,144100000)), "heat")
C = k**3 * Q(9, 2048)
verify(Q(3,4)**3 / 96 == Q(9,2048), "optimized coefficient")
verify(96 / Q(2,7)**3 == 4116 and 21*14**2 == 4116, "cap")
verify(21*k/8 * 4116 < 625, "N<25")
verify(C * Q(331,10)**4 > 1, "R envelope")
verify(7*k/8*Q(331,10) <= Q(5,3), "first coefficient")
verify((k/8)**2/21*Q(331,10)**3 <= Q(9,100), "second coefficient")
verify(Q(9,5)**10 < C*150**4 and 2*3**4 > 150, "small N")

# q = 900 [(x^3 - (5/3)(x^2-1))^2 - (9/100)x^5(x^2-1)] - 1
r = [Q(5,3), 0, Q(-5,3), 1]
q = [int(900*v) for v in polyproduct(r, r)] + [0]
verify(all(900*v == q[j] for j,v in enumerate(polyproduct(r, r))), "integrality")
q[0] -= 1
q[5] += 81
q[7] -= 81


def homogeneous(lo, hi):
    """Coeffs in u^(7-j) v^j of [4(u+v)]^7 q((lo*u+hi*v)/(4(u+v)))."""
    coeff = [0]*8
    for d, w in enumerate(q):
        for j in range(d+1):
            for m in range(8-d):
                coeff[j+m] += (w * 4**(7-d) * comb(d,j) * lo**(d-j)
                               * hi**j * comb(7-d,m))
    return coeff


for left, right in [(4,9), (9,20)]:
    row = homogeneous(left, right)
    verify(min(row) > 0, "Bernstein positivity")
    print(f"[{left}/4, {right}/4]  {row}")

lo, hi = Q("0.24668076575984"), Q("0.24668076575985")
verify(lo**10 < C < hi**10 < Q("0.246681")**10, "rounding")
print(f"k = {k}, C^10 = {C}")
print("0.24668076575984 < C < 0.24668076575985")
with localcontext() as ctx:
    ctx.prec = 28
    root = lambda t: (Decimal(t.numerator) / t.denominator)**Decimal("0.1")
    for label, t in [("Ding et al.", Q(45,2048)), ("local", 5*C), ("paired", C)]:
        print(f"{label:14} {root(t)}")
    print(f"relative drop from local coefficient = {(1-root(Q(1,5)))*100:.8f}%")
print("All rational checks passed.")
