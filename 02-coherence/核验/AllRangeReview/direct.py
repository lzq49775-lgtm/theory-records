"""Independent finite certificate for section 5, k=5..99.

No input files and no external packages.  Float arithmetic ONLY proposes
test points. Every acceptance test uses signed integers with outward rounding.
"""
import math
from dataclasses import dataclass
from functools import lru_cache

S = 10**32


def require(condition, *label):
    if not condition:
        raise ArithmeticError(label)


def ceil_div(a, b):
    return -(-a // b)


@dataclass(frozen=True)
class Box:
    lo: int
    hi: int

    def __post_init__(self):
        require(type(self.lo) is type(self.hi) is int and self.lo <= self.hi, self)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, b):
        b = box(b)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-box(b))

    def __rsub__(self, b):
        return box(b) + (-self)

    def __mul__(self, b):
        b = box(b)
        p = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(p)//S, ceil_div(max(p), S))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = box(b)
        require(b.lo > 0, "divisor", b)
        return self * Box(S*S // b.hi, ceil_div(S*S, b.lo))

    def __rtruediv__(self, b):
        return box(b) / self

    def root(self):
        require(self.lo >= 0, "sqrt", self)
        return Box(math.isqrt(self.lo*S), math.isqrt(self.hi*S)+1)


def box(a):
    if isinstance(a, Box):
        return a
    return Box(a*S, a*S)


def point(a):
    return Box(a, a)


def atan_small(x):
    # 60 terms, remainder bounded by 2^-121 / 121 < 1/S.
    require(0 < x.lo and 2*x.hi <= S and S < 121 * 2**121, "atan")
    a = box(0)
    for i in range(59, -1, -1):
        a = box(1)/(2*i+1) - x*x*a
    return x*a + Box(-1, 1)


PI = 4*(atan_small(box(1)/2) + atan_small(box(1)/3))
require(3*S < PI.lo and 7*PI.hi < 22*S, "pi")


@lru_cache(None)
def trig(h):
    # 18 sine and cosine terms for |h|<1. Next terms < 1/36! < 1/S.
    require(0 < h.lo and h.hi < S < math.factorial(36), "angle")
    sn = cs = box(1)
    z = h*h
    for i in range(34, 0, -2):
        sn = 1 - z*sn/(i*(i+1))
        cs = 1 - z*cs/(i*(i-1))
    return h*sn + Box(-1, 1), cs + Box(-1, 1)


def atanh_small(x):
    if 2*x.hi > S:
        require(x.lo > 0 and 4*x.hi < 3*S, "second halving", x)
        return 2*atanh_small(x/(1+(1-x*x).root()))
    # 60 positive terms. Tail <= 2^-121 / (121*(1-1/4)) < 1/S.
    require(x.lo > 0 and 2*x.hi <= S and 4*S < 3*121*2**121, "atanh", x)
    z, a = x*x, box(0)
    for i in range(59, -1, -1):
        a = box(1)/(2*i+1) + z*a
    return x*a + Box(0, 1)


def atanh(x):
    return 2*atanh_small(x/(1+(1-x*x).root()))


def ring(n, rho):
    """Return F_n/2, beta_n and m(x)-B(H)."""
    h = PI/n
    sn, cs = trig(h)
    x = rho*sn/cs
    require(0 < x.lo <= x.hi < S, "admissible", n)
    u = atanh(x)
    beta = n*rho*rho/(cs*cs-rho*rho*sn*sn)
    return n*u/(2*sn*cs), beta, x/((1-x*x)*u) - (cs*cs-sn*sn+sn*cs/h)


def cost(beta, h, d):
    """Evaluate H_beta / 2 and its log-derivative numerator m-B."""
    sn, cs = trig(h)
    n = PI/(h*(1-d))
    y = (beta/n).root()*sn
    ch = (1+y*y).root()
    u = 2*atanh_small(y/(1+ch))
    return n*(u+y*ch)/(2*sn*cs), y*ch/u-(cs*cs-sn*sn+sn*cs/h)


def propose(fun, lo, hi, radius):
    # Untrusted float search. The certified sign tests use the returned
    # rational endpoints. Any failure of the heuristic stops the program.
    for _ in range(58):
        mid = (lo+hi)/2
        if fun(mid) < 0:
            lo = mid
        else:
            hi = mid
    a = round(mid*10**10)
    return Box((a-radius)*(S//10**10), (a+radius)*(S//10**10))


def trial_F(n, r):
    h = math.pi/n
    return n*math.atanh(r*math.tan(h))/math.sin(2*h)


def trial_der(beta, h, d):
    y = math.sin(h)*math.sqrt(beta*h*(1-d)/math.pi)
    return (y*math.sqrt(1+y*y)/math.asinh(y)
            - math.cos(2*h)-math.sin(2*h)/(2*h))


def stress(k, rho):
    """Check actual ring geometries on both sides of each crossing.

    The nonwinning regular ring defeats the winner's geometric support.
    This tests the need for slope transfer. All costs here are half-costs.
    """
    tx = 1/rho
    xs = {}
    for j, other, sign in ((k, k+1, 1), (k+1, k, -1)):
        t = tx+sign*tx/(200*k)
        fj, beta, mb = ring(j, 1/t)
        fo, _, _ = ring(other, 1/t)
        xs[j] = fj
        require(mb.lo > 0 if j == k else mb.hi < 0, k, j, "between contacts")
        require(fj.hi < fo.lo, k, j, "winner")
        require(cost(beta, PI/other, box(0))[0].hi < (fj+beta*t/2).lo,
                k, j, "opposing geometry defeats direct support")
        _, gamma, _ = ring(other, rho)
        require((fj+gamma*t/2).hi < cost(gamma, PI/other, box(0))[0].lo,
                k, j, "transfer restores strict inequality")
    # A tempting invalid relaxation: normalize each independent ring to Q=1.
    require(((xs[k]+xs[k+1])/2).hi < ring(k, rho)[0].lo,
            k, "artificial mixture should violate bound")


def inspect(k):
    rho = propose(lambda r: trial_F(k, r)-trial_F(k+1, r),
                  k/10, 0.9/math.tan(math.pi/k), 1)
    r, s = point(rho.lo), point(rho.hi)
    require(ring(k, r)[0].hi < ring(k+1, r)[0].lo and
            ring(k, s)[0].lo > ring(k+1, s)[0].hi, k, "crossing")
    stress(k, rho)
    d = box(1)/80 if k <= 12 else box(2017)/(1000*k*k)
    low_angle = PI/18 if k <= 12 else PI*19/(25*k)
    required_gap = 190 if k <= 12 else 146
    beta_pair = []
    for n in (k, k+1):
        f, beta, mb = ring(n, rho)
        beta_pair.append(beta)
        require(mb.lo > 0 if n == k else
                (mb.hi < 0 and -1000*mb.lo < required_gap*S), k, n, "m-B")
        ref = f+beta/(2*rho)
        val, der = cost(beta, low_angle, box(0))
        require(der.hi < 0 and val.lo > ref.hi, k, n, "angle cutoff")
        a = propose(lambda h: trial_der(beta.lo/S, h, d.lo/S), 0.01, 0.99, 5)
        require(cost(beta, point(a.lo), d)[1].hi < 0 and
                cost(beta, point(a.hi), d)[1].lo > 0, k, n, "minimum")
        ratio = cost(beta, a, d)[0]/ref
        min_ratio = 100040 if k <= 12 else 100003
        require(100000*ratio.lo > min_ratio*S, k, n, "defect")
        yield k, n, ratio.lo, (val/ref).lo, -mb.lo
    require(beta_pair[0].lo > beta_pair[1].hi, k, "slope order")


def digits(a):
    t = a//(S//10**10)
    return f"{t//10**10}.{t%10**10:010d}"


if __name__ == "__main__":
    for first, last in ((5, 12), (13, 99)):
        rows = [row for k in range(first, last+1) for row in inspect(k)]
        require(len(rows) == 2*(last+1-first), "coverage")
        print(f"k={first}..{last} ({len(rows)} supports)")
        for idx, name in ((2, "defect test"), (3, "small-angle test")):
            row = min(rows, key=lambda r: r[idx])
            print(f"  {name} ratio >= {digits(row[idx])} (limiting check {row[:2]})")
        gap = max(r[4] for r in rows)
        print(f"  right gap B-m <= {digits(gap+S//10**10)}")
    print("PASS: 95 crossings and 190 direct cost tests")
    print("PASS: 190 off-crossing support transfers and 95 invalid mixture tests")
