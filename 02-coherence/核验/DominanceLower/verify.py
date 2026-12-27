"""Rational checks for the four supports in README.md. Python 3.10+, no packages."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

S = 10**22


def need(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def ceildiv(a, b):
    return -(-a // b)


@dataclass(frozen=True)
class Box:
    lo: int
    hi: int

    def __post_init__(self):
        need(type(self.lo) is type(self.hi) is int and self.lo <= self.hi, self)

    def __add__(self, other):
        other = box(other)
        return Box(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = box(other)
        z = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Box(min(z)//S, ceildiv(max(z), S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = box(other)
        need(other.lo > 0)
        return self * Box(S*S//other.hi, ceildiv(S*S, other.lo))

    def __rtruediv__(self, other):
        return box(other)/self

    def sqrt(self):
        need(self.lo >= 0)
        return Box(isqrt(self.lo*S), isqrt(self.hi*S)+1)


def box(x):
    if isinstance(x, Box):
        return x
    if isinstance(x, Q):
        return box(x.numerator)/x.denominator
    return Box(x*S, x*S)


def minimum(a, b):
    a, b = box(a), box(b)
    return Box(min(a.lo, b.lo), min(a.hi, b.hi))


def atan_small(k):
    # Alternating series at 1/k.
    need(k >= 2 and k**81 * 81 > S)
    z, y = box(1)/k, box(0)
    for i in reversed(range(40)):
        y = box(1)/(2*i+1) - z*z*y
    return z*y + Box(-1, 1)


PI = 4*(atan_small(2)+atan_small(3))
need(3*S < PI.lo and 7*PI.hi < 22*S)


@lru_cache(None)
def trig(h):
    # The Taylor error at the midpoint is <1/S.
    # Sine and cosine are each 1-Lipschitz on the full interval.
    m = (h.lo+h.hi)//2
    need(abs(m) <= 3*S and 3**36*S < factorial(36))
    x = Box(m, m)
    z = x*x
    s = c = box(1)
    for j in range(34, 0, -2):
        s = 1-z*s/(j*(j+1))
        c = 1-z*c/(j*(j-1))
    err = h.hi-m+1
    return x*s+Box(-err, err), c+Box(-err, err)


def atanh(x):
    # Omitted tail <= (4/5)^281 / (281*(1-(4/5)^2)).
    need(0 < x.lo and 5*x.hi <= 4*S)
    need(4**281*25*S < 5**281*281*9)
    z, p = x*x, box(0)
    for i in reversed(range(140)):
        p = box(1)/(2*i+1)+z*p
    return x*p+Box(0, 1)


def tangent(beta, x, gamma):
    f = atanh(x)-gamma*x
    g = 1/(1-x*x)-gamma
    length = 2*x*(g/beta).sqrt()
    u = 4*f/length
    v = 2*(x*g-f)/(length*length)
    need(u.lo > 0 and v.lo > 0)
    return u, v


def scalar_checks():
    # The two endpoints suffice by convexity in rho.
    for name, (beta, target, xs, lo, hi, delta, t, m) in TRACES.items():
        for r in [lo, hi]:
            need((Q(82, 10)*r*r + beta-target*r)/Q(9, 10) < delta)
        need(1/t+64/(9-t) > 9+delta)
        need(t*((9-t)/8)**8 > m*((9-m)/8)**8)

    # Loss from omitting a squared norm delta outside a cycle.
    m = Q(3, 20)
    need(Q(102, 5)*(1-m) > 10*Q(63, 50)**2)
    k = Q(102, 5)*m/Q(61, 50)
    need(k == Q(153, 61) and k*Q(2, 5)*2 < Q(21, 10))
    need((k*Q(2, 5)*Q(2, 3))**2 < Q(5, 4)**2 * Q(31, 100))
    # 7.1*delta - 2.1*delta - 1.25*delta^(3/4) >= -0.003.
    need(27*Q(5, 4)**4 / (256*5**3) < Q(3, 1000))


TRACES = {
    "trace1": (Q("10.5"), Q("17.05"), [800,769,678,593,519,456,435,658],
               Q(1), Q("1.12"), Q("1.88"), Q("2.93"), Q("0.14")),
    "trace2": (Q(13), Q("19.285"), [800,799,713,631,557,492,437,598],
               Q("1.12"), Q("1.22"), Q("1.88"), Q("2.93"), Q("0.14")),
    "trace3": (Q(15), Q("20.97"), [780,800,730,656,582,517,461,558],
               Q("1.22"), Q("1.26"), Q("1.802"), Q("2.88"), Q("0.15")),
}


def parameters(case, n):
    if case == "small":
        beta, x, target = box(12), box(577)/1000, box(21)
    elif case == "high":
        beta = box(2162)/100
        x = box(680 if n == 6 else 606)/1000
        target = box(126)/10 + beta*50/63
    elif case in TRACES:
        b, t, xs = TRACES[case][:3]
        beta, target, x = box(b), box(t), box(xs[n-3])/1000
    elif case == "radial":
        beta, x = box(102)/5, box(594)/1000
        # f(1/sqrt(n)) = 1/sqrt(n) - r0/3.
        fn = 1/box(n).sqrt()-box(31)/300
        v0 = n*(10-n)*fn*fn/25
        target = box(61)/5+box(1020)/61-box(153)*v0/61+box(3)/1000
    else:
        raise ValueError(case)
    gamma = box(9)*(box(1)/2 - box(1)/n)/10 if case in TRACES else box(0)
    u, v = tangent(beta, x, gamma)
    if case == "radial":
        need(u.lo > 8*S and 2*PI.lo > 625*S//100)
        need((u*(box(3)/5).sqrt()*5/4).lo > 71*S//10)
    return u, v, target


def certify(case, n):
    U, V, target = parameters(case, n)
    eta = PI/n
    denom = trig(eta)[0]*trig(2*eta)[0]
    c = box(2)/5
    r0 = box(31)/100
    D = 1-(1-c).sqrt()
    pending = [Box(eta.lo, (PI.hi+1)//2)]
    smallest = 10**12
    leaves = 0
    while pending:
        h = pending.pop()
        sn, cs = trig(h)
        p = (PI/h).sqrt()
        a = trig(h-eta)[0]*trig(2*eta-h)[0]/denom
        d = Box(max(a.lo, 0), max(a.hi, 0))
        if case != "radial":
            residual = U*p*(1+d).sqrt()+2*V*sn-target*cs
            lower = residual.lo
        else:
            k = r0*p
            k2 = k*k
            u_l = (k2+(k2*k2+4*k2).sqrt())/2

            def residual(u):
                y = p*(1+u).sqrt()
                lp = y-D*minimum(y, u/r0)
                ep = 1-c*minimum(1, u)
                return U*lp+2*V*sn*ep-target*cs

            lower = min(residual(u).lo for u in (d, box(1), u_l))
        if lower > 0:
            smallest = min(smallest, lower*10**9//S)
            leaves += 1
        else:
            need(h.hi-h.lo > S//10**10, "unresolved", case, n, h, lower)
            mid = (h.lo+h.hi)//2
            pending.extend([Box(h.lo, mid), Box(mid, h.hi)])
    return leaves, smallest


if __name__ == "__main__":
    scalar_checks()
    print("PASS scalar inequalities")
    print("support  n   terminal intervals   min floor(1e9 * residual)")
    for case in ["small", "high", *TRACES, "radial"]:
        for n in range(3, 10 if case == "small" else 11):
            leaves, smallest = certify(case, n)
            print(f"{case:7} {n:2} {leaves:12} {smallest:23}")
    print("PASS all 47 cases")
