"""Verify eight adjacent-ring crossings and the scalar support margins.

Uses the same rational trigonometric enclosures as ../Envelope/certify.py.
No third-party packages and no floating-point operations.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from runpy import run_path

source = run_path(str(Path(__file__).resolve().parents[1] / "Envelope" / "certify.py"))
check, floor_at, ceil_at = (source[k] for k in ("check", "floor_at", "ceil_at"))
trig, atanh, evaluate, ring = (source[k] for k in ("trig", "atanh", "evaluate", "ring"))
SCALE = 10**28


class I:
    """Closed interval, both endpoints rounded outwards at each operation."""
    def __init__(self, a, b=None):
        if isinstance(a, I):
            self.lo, self.hi = a.lo, a.hi
            return
        self.lo = floor_at(F(a), SCALE)
        self.hi = ceil_at(F(a if b is None else b), SCALE)
        check(self.lo <= self.hi, "invalid endpoints")

    def __add__(self, other):
        rhs = I(other)
        return I(self.lo+rhs.lo, self.hi+rhs.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-I(other))

    def __rsub__(self, other):
        return I(other) + (-self)

    def __mul__(self, other):
        rhs = I(other)
        z = [x*y for x in (self.lo, self.hi) for y in (rhs.lo, rhs.hi)]
        return I(min(z), max(z))

    __rmul__ = __mul__

    def __truediv__(self, other):
        rhs = I(other)
        check(rhs.lo > 0, "nonpositive divisor")
        return self * I(1/rhs.hi, 1/rhs.lo)

    def __rtruediv__(self, other):
        return I(other) / self

    def sqrt(self):
        check(self.lo >= 0, "negative square root")
        def root(x):
            return isqrt(int(x*SCALE**2))
        return I(F(root(self.lo), SCALE), F(root(self.hi)+1, SCALE))


P = I(*source["PI"])


def sincos(h):
    check(0 < h.lo <= h.hi < 1, "trigonometric interval")
    return (I(trig(h.lo, 1)[0], trig(h.hi, 1)[1]),
            I(trig(h.hi, 0)[0], trig(h.lo, 0)[1]))


def inverse_tanh(x):
    check(0 < x.lo <= x.hi < F(4,5), ("atanh domain", x.lo, x.hi))
    return I(atanh(x.lo)[0], atanh(x.hi)[1])


def surface(q, h, defect):
    """Lower-cost surface and sign-controlling derivative numerator."""
    s, c = sincos(h)
    Y = P / (h * (1-defect))
    a = 2*q*s / Y.sqrt()
    ch = (1+a*a).sqrt()
    u = inverse_tanh(a/ch)
    B = c*c - s*s + s*c/h
    m = a*ch/u
    return Y * (u+a*ch)/(s*c), m-B


# Each row: k, floor(1e10*rho_cross), then two trial angles in millionths
# of a radian. Derivative signs and crossing signs are checked below.
DATA = [
    (5,   7482618573, 573258, 578756),
    (6,  11921112404, 479209, 493595),
    (7,  15371165946, 412233, 429950),
    (8,  18477820975, 362362, 380333),
    (9,  21413905540, 323696, 340634),
    (10, 24249790748, 292751, 308220),
    (11, 27020645422, 267366, 281304),
    (12, 29746398179, 246130, 258624),
]
D = F(1,80)


def show(x):
    def render(q):
        digits = 10**7
        integer, mantissa = divmod(int(abs(q)*digits), digits)
        return ("-" if q < 0 else "") + str(integer) + "." + str(mantissa).zfill(7)
    return "["+render(floor_at(x.lo,10**7))+", "+render(ceil_at(x.hi,10**7))+"]"


def verify(k, r, lower, upper):
    rho = I(F(r,10**10), F(r+1,10**10))
    for i, v in enumerate((rho.lo, rho.hi)):
        a = evaluate((v, v), ring(k))[0]
        b = evaluate((v, v), ring(k+1))[0]
        check((a[0] > b[1]) if i == 0 else (a[1] < b[0]), (k, "crossing"))
    print("k =", k, "rho_cross", source["bounds"]((rho.lo, rho.hi), 10))
    for n, angle in [(k,lower), (k+1,upper)]:
        h = P/n
        s, c = sincos(h)
        x = rho*s/c
        u = inverse_tanh(x)
        m = x/((1-x*x)*u)
        B = c*c-s*s+s*c/h
        delta = B-m
        if n == k+1:
            check(delta.lo > 0 and delta.hi < F(19,100), (k,n,"B-m"))
        else:
            check(delta.hi < 0, (k,n,"B-m"))
        q = x*I(n).sqrt()/(2*s*(1-x*x).sqrt())
        level = surface(q, h, F(0))[0]
        low_test, low_der = surface(q, P/18, F(0))
        check(low_der.hi < 0 and low_test.lo > level.hi, (k,n,"small angles"))
        a = F(angle-1,10**6)
        b = F(angle+1,10**6)
        check(surface(q, I(a), D)[1].hi < 0, (k,n,"root left"))
        check(surface(q, I(b), D)[1].lo > 0, (k,n,"root right"))
        ratio = surface(q, I(a,b), D)[0] / level
        check(ratio.lo > F(10004,10000), (k,n,"1/80 defect"))
        print("  n =",n,"B-m",show(delta)," min H/Hn",show(ratio),
              " H(pi/18)/Hn", show(low_test/level))
        # Independent alternative for same-length cycles using (T7)-(T8).
        if n >= 7:
            slope = (3*c*c-s*s)/(c*c-3*s*s)
            chord = 1/(1+(1/(2*s*c)).sqrt())
            weight = (m-1)/(m+1)
            check(((1-weight)*chord+weight*slope).lo > 1, (k,n,"same length"))


if __name__ == "__main__":
    check([row[0] for row in DATA] == list(range(5,13)), "coverage")
    left, right = F("3.118441614215"), F("3.118441614216")
    check(evaluate((left,left),ring(13))[1][0] > 0, "rho_13 lower")
    check(evaluate((right,right),ring(13))[1][1] < 0, "rho_13 upper")
    print("rho_13", source["bounds"]((left,right), 12))
    for row in DATA:
        verify(*row)
    check(F(1,9)**2 < D < F(9,80)**2, "sqrt D")
    check(1-D-2*P.hi*F(9,80) > 18*D, "all candidate supports coincide")
    check(2*P.hi*F(9,80) < F(3,4)*(1-D), "radial ratio")
    check(1/((1-D)*(1-(F(1,3)+F(1,8))**2)) < F(4,3), "angle factor")
    check(D/(1-D) < F(1,13)*F(2,3)/2, "Fourier exclusion")
    print("PASS. All 16 support tests and margins passed with rational arithmetic.")
