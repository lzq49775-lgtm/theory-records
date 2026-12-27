"""All-positive-rate optimum for the P=2 preparation problem. Python >=3.10.

All interval endpoints are integers scaled by S. No floating point results
enter the proof. A floating-point bisection proposes times for bracketing.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import math

BITS = 192
S = 1 << BITS


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


@lru_cache(maxsize=100000)
def negexp(z):
    """Outward enclosure of S*exp(-z/S), z an integer, abs(z) <= 128*S."""
    require(abs(z) <= 128*S, "exp argument")
    # At |x| <= 2^-10, the 17th-order Taylor remainder has magnitude
    # <= 2 * 2^-180 / 18! < 2^-192. Horner, then 17 squarings.
    lo = hi = S
    for j in range(17, 0, -1):
        den = j << (BITS + 17)
        left, right = (-z*hi, -z*lo) if z >= 0 else (-z*lo, -z*hi)
        lo, hi = S + left//den, S - (-right)//den
    lo -= 1
    hi += 1
    require(lo >= 0, "nonnegative for squaring")
    for _ in range(17):
        lo, hi = (lo*lo) >> BITS, -((-hi*hi) >> BITS)
    return lo, hi


class I:
    __slots__ = ("l", "h")

    def __init__(self, l, h):
        require(type(l) is int and type(h) is int and l <= h, "invalid interval")
        self.l, self.h = l, h

    def __add__(self, b):
        if isinstance(b, I):
            return I(self.l + b.l, self.h + b.h)
        if type(b) is int:
            return I(self.l + b*S, self.h + b*S)
        return NotImplemented

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if type(b) is int:
            return I(self.l*b, self.h*b) if b >= 0 else I(self.h*b, self.l*b)
        if not isinstance(b, I):
            return NotImplemented
        l, h, L, H = self.l, self.h, b.l, b.h
        if l >= 0 and L >= 0:
            return I((l*L) >> BITS, -((-h*H) >> BITS))
        t = (l*L, l*H, h*L, h*H)
        return I(min(t) >> BITS, -((-max(t)) >> BITS))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if type(b) is int and b > 0:
            return I(self.l//b, -((-self.h)//b))
        if not isinstance(b, I):
            return NotImplemented
        require(b.l > 0, "positive denominator")
        return self * I((S*S)//b.h, -((-S*S)//b.l))

    def __rtruediv__(self, b):
        return point(b) / self

    def expm(self):
        return I(negexp(self.h)[0], negexp(self.l)[1])

    def mid(self):
        k = (self.l + self.h)//2
        return I(k, k)

    def halves(self):
        k = self.mid().l
        require(self.l < k < self.h, "bisection depth")
        return I(self.l, k), I(k, self.h)

    def inside(self, b):
        return b.l < self.l and self.h < b.h

    def decimal(self, n=32):
        def digit(k):
            return ("-" if k < 0 else "") + f"{abs(k)//10**n}.{abs(k)%10**n:0{n}d}"
        return f"[{digit(self.l*10**n//S)}, {digit(-((-self.h*10**n)//S))}]"


def point(x):
    z = Fraction(x) * S
    return I(math.floor(z), math.ceil(z))


def span(x, y):
    return I(point(x).l, point(y).h)


def timeeq(r, s):
    return r - (1-r)*s.expm() - ((1-r)*s).expm()


@lru_cache(maxsize=50000)
def bracket(k):
    require(0 < k < S, "stationary rate ratio")
    # Only a hint. The inequalities are rechecked on intervals below.
    r = k/S
    l, h = 0.0, 16.0
    for _ in range(32):
        s = (l+h)*0.5
        if r - (1-r)*math.exp(-s) - math.exp(-(1-r)*s) > 0:
            h = s
        else:
            l = s
    j = int(l*(1 << 26))
    lo, hi = (j-2) << (BITS-26), (j+3) << (BITS-26)
    u = I(k, k)
    require(lo > 0 and timeeq(u, I(lo, lo)).h < 0, "lower time bracket")
    require(timeeq(u, I(hi, hi)).l > 0, "upper time bracket")
    return lo, hi


@lru_cache(maxsize=50000)
def timebox(al, ah, bl, bh):
    low = al*S//bh
    high = -((-ah*S)//bl)
    return I(bracket(high)[0] if high < S else 0, bracket(low)[1])


def terms(a, w, sign):
    u, v = (a/2).expm(), (a*w/2).expm()
    c = 1-u
    m = sign*(1+u-2*v)
    z = 2*c*m/a
    # k = a*dz/da, d = sign*dz/dw
    k = (u-2*c/a)*m + sign*c*(2*w*v-u)
    d = 2*c*v
    return z, k, d


def score(a, b, w, s):
    A, _, _ = terms(a, w, -1)
    B, _, _ = terms(b, w, +1)
    q = (1+s.expm())/(1+(a*s/b).expm())
    return (1-q)*A*B/(A+q*B), q*B/(A+q*B)


def equations(a, b, w, s):
    A, ka, da = terms(a, w, -1)
    B, kb, db = terms(b, w, +1)
    y = s.expm()
    q = (1+y)/(1+(a*s/b).expm())
    p = (b-a)*(1+y)
    g = a*s*(A+B)
    return (ka*p*B - A*g, kb*p*A + q*B*g,
            db*A*A - q*da*B*B, timeeq(a/b, s))


def gradient(a, b, w, s):
    """Gradient of H in (a,b,w,s) coordinates and dH/dA, dH/dB."""
    A, ka, da = terms(a, w, -1)
    B, kb, db = terms(b, w, +1)
    y, x = s.expm(), (a*s/b).expm()
    q = (1+y)/(1+x)
    den = (A+q*B)*(A+q*B)
    ha, hb = (1-q)*q*B*B/den, (1-q)*A*A/den
    hq = -A*B*(A+B)/den
    qa = q*x*s/(b*(1+x))
    qs = (q*x*a/b-y)/(1+x)
    return (ha*ka/a+hq*qa, hb*kb/b-hq*qa*a/b, hb*db-ha*da, hq*qs), ha, hb


# A feasible evaluation and a strictly larger local box for the root proof.
seed = tuple(map(point, ("0.78666009575642", "14.6321288920398",
                         "0.265692948792497", "3.69609187781913")))
local = (span(".78", ".794"), span("14.55", "14.72"),
         span(".264", ".267"), span("3.67", "3.72"))


def cover():
    # The cutoff lies below half the feasible score. Checking all stationary
    # points above it also tests whether clipping can cease at larger P.
    target = point(".01398").h
    a0,b0,w0,s0 = seed
    require(0 < a0.l < b0.l and a0.h < b0.l and 0 < w0.l < w0.h < S
            and s0.l > 0 and terms(a0,w0,-1)[0].l > 0
            and terms(b0,w0,+1)[0].l > 0, "feasible seed")
    require(score(*seed)[0].l > 2*target, "lower bound")
    stats = Counter()
    # H <= min(A,B/2). 1/40 < a < b < 72, 1/5 < b, 1/40 < w < 1/2.
    stack = [(span(".025", 72), span(".2", 72), span(".025", ".5"))]
    while stack:
        a, b, w = stack.pop()
        if a.l >= b.h:
            stats["order"] += 1
            continue
        B, kb, db = terms(b, w, +1)
        if B.h <= 2*target or kb.l >= 0:
            stats["fast"] += 1
            continue
        A, ka, da = terms(a, w, -1)
        if A.h <= target or ka.h <= 0:
            stats["slow"] += 1
            continue
        A, B = I(max(A.l, target), A.h), I(max(B.l, 2*target), B.h)
        s = timebox(a.l, a.h, b.l, b.h)
        y = s.expm()
        rs = a*s/b
        q = (1+y)/(1+I(rs.l, min(rs.h, s.h)).expm())
        q = I(max(q.l, S//2), min(q.h, S))
        U, V = I(A.h, A.h), I(B.h, B.h)
        if ((1-q)*U*V/(U+q*V)).h <= target:
            stats["value"] += 1
            continue
        fw = db*A*A - q*da*B*B
        if fw.h < 0 or fw.l > 0:
            stats["switch"] += 1
            continue
        p, g = (b-a)*(1+y), a*s*(A+B)
        fa, fb = ka*p*B - A*g, kb*p*A + q*B*g
        if fa.l > 0 or fa.h < 0 or fb.l > 0 or fb.h < 0:
            stats["rates"] += 1
            continue
        if all(x.inside(y) for x,y in zip((a,b,w,s),local)):
            stats["local"] += 1
            continue
        # Split the coordinate with largest relative diameter.
        xyz = (a,b,w)
        idx = max(range(3), key=lambda i: ((xyz[i].h-xyz[i].l)*S)//xyz[i].l)
        for sub in xyz[idx].halves():
            stack.append(xyz[:idx] + (sub,) + xyz[idx+1:])
        stats["split"] += 1
    require(stats["local"] and sum(stats.values()) == 2*stats["split"]+1,
            "subdivision count")
    print("Global cover", dict(stats))


class D:
    """First-order jet with four interval partial derivatives."""

    def __init__(self, value, deriv):
        self.v, self.d = value, tuple(deriv)

    def __neg__(self):
        return D(-self.v, (-x for x in self.d))

    def __add__(self, b):
        if isinstance(b, D):
            return D(self.v + b.v, (x+y for x,y in zip(self.d,b.d)))
        return D(self.v+b, self.d)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if isinstance(b, D):
            return D(self.v*b.v, (self.v*y + x*b.v for x,y in zip(self.d,b.d)))
        return D(self.v*b, (x*b for x in self.d))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if isinstance(b, D):
            ratio = self.v/b.v
            return D(ratio, ((x-ratio*y)/b.v for x,y in zip(self.d,b.d)))
        return D(self.v/b, (x/b for x in self.d))

    def expm(self):
        y = self.v.expm()
        return D(y, (-y*x for x in self.d))


N = range(4)


def inverse(jac):
    # Exact rational inverse of a point approximation to the Jacobian.
    mat = [[Fraction(x.mid().l, S) for x in row] +
           [Fraction(i==j) for j in N] for i,row in enumerate(jac)]
    for i in N:
        pivot = mat[i][i]
        require(pivot != 0, "nonzero pivot")
        mat[i] = [x/pivot for x in mat[i]]
        for j in N:
            if i != j:
                mat[j] = [x - mat[j][i]*y for x,y in zip(mat[j], mat[i])]
    return [[point(x) for x in row[4:]] for row in mat]


def refine(box):
    mid = [x.mid() for x in box]
    jet = [D(x, (point(int(i==j)) for j in N)) for i,x in enumerate(box)]
    jac = [y.d for y in equations(*jet)]
    C = inverse(jac)
    err = [[int(i==j) - sum(C[i][k]*jac[k][j] for k in N)
            for j in N] for i in N]
    # Weighted infinity norm with the widths as weights.
    widths = [x.h-x.l for x in box]
    norm = max(Fraction(sum(max(abs(e.l), abs(e.h))*w
                            for e,w in zip(row, widths)), S*widths[i])
               for i,row in enumerate(err))
    require(norm < 1, "Jacobian contraction")
    val = equations(*mid)
    K = [mid[i] - sum(C[i][j]*val[j] for j in N)
         + sum(err[i][j]*(box[j]-mid[j]) for j in N) for i in N]
    require(all(k.inside(x) for k,x in zip(K,box)), "Krawczyk inclusion")
    return K, norm


def isolate():
    box = local
    for i in range(12):
        box, norm = refine(box)
        print("Krawczyk", i+1, "norm <=", math.ceil(norm*1000000), "/ 1000000")
        if max(x.h-x.l for x in box)*10**38 < S:
            break
    a,b,w,s = box
    m, p = score(*box)
    values = {"a":a, "b":b, "w":w, "s":s, "t":s/b, "slow_weight":p,
              "M(2)":m, "M(2)/2":m/2, "P*":2/(1-w)}
    for key,x in values.items():
        require((x.h-x.l)*10**34 < S, "final interval width")
        print(key, x.decimal())
    return values


def onset(values):
    box = [values[k] for k in ("a","b","w","s")]
    a,b,w,s = box
    jet = [D(x, (point(int(i==j)) for j in N)) for i,x in enumerate(box)]
    grad, ha, hb = gradient(*jet)
    require(all(g.v.l <= 0 <= g.v.h for g in grad), "gradient includes zero")
    # The Hessian is symmetric. Positive interval pivots imply positive
    # definiteness of -H''. Eliminate with rhs e_w for its inverse column.
    mat = [[-u for u in g.d] + [point(int(i==2))] for i,g in enumerate(grad)]
    for i in N:
        pivot = mat[i][i]
        require(pivot.l > 0, "positive pivot")
        print("pivot", i+1, pivot.decimal(16))
        mat[i] = [x/pivot for x in mat[i]]
        for j in N:
            if i != j:
                mat[j] = [x-mat[j][i]*y for x,y in zip(mat[j],mat[i])]
    mu = mat[2][-1]
    gamma = (ha.v*a*(a*(1+w)/2).expm()-hb.v*b*(b*(1+w)/2).expm())/2
    G = gamma/(1+2*gamma*mu)
    require(gamma.l > 0 and mu.l > 0, "clipping loss")
    print("gamma", gamma.decimal(24))
    print("mu", mu.decimal(24))
    print("G", G.decimal(24))
    print("C", (2*G/(values["P*"]*values["P*"]*values["P*"])).decimal(24))
    for key, row in zip(("a","b","w","s"),mat):
        print("d"+key+"/deta at 0+", (2*G*row[-1]).decimal(24))


if __name__ == "__main__":
    cover()
    onset(isolate())
