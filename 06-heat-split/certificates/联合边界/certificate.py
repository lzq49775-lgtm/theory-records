"""Outward-rounded tests of the threshold and a fixed-g, three-unit witness.

No packages, network or file writes. Use CPython 3.11+ without -O.
All constants are decimal strings or small integers. Decimal's exp, ln and
sqrt have correctly rounded results. We pad these results by an extra ulp in
both directions. Algebraic operations use separate directed contexts.
"""
from decimal import (Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING,
                     ROUND_HALF_EVEN)
from functools import lru_cache

C = getcontext()
C.prec = 46
C.rounding = ROUND_HALF_EVEN
DN = C.copy()
DN.rounding = ROUND_FLOOR
UP = C.copy()
UP.rounding = ROUND_CEILING
ONE = D(1)


class I:
    __slots__ = ("l", "u")

    def __init__(self, l, u=None):
        self.l = D(l)
        self.u = self.l if u is None else D(u)
        assert self.l <= self.u

    def __neg__(self):
        return I(self.u.copy_negate(), self.l.copy_negate())

    def __add__(self, b):
        b = box(b)
        return I(DN.add(self.l, b.l), UP.add(self.u, b.u))

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-box(b))

    def __rsub__(self, b):
        return box(b) + (-self)

    def __mul__(self, b):
        b = box(b)
        lo = min(DN.multiply(x, y) for x in (self.l, self.u) for y in (b.l, b.u))
        hi = max(UP.multiply(x, y) for x in (self.l, self.u) for y in (b.l, b.u))
        return I(lo, hi)

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = box(b)
        if b.l <= 0 <= b.u:
            raise ZeroDivisionError()
        return self * I(DN.divide(ONE, b.u), UP.divide(ONE, b.l))

    def __rtruediv__(self, b):
        return box(b) / self

    def exp(self):
        return I(self.l.exp().next_minus(), self.u.exp().next_plus())

    def ln(self):
        return I(self.l.ln().next_minus(), self.u.ln().next_plus())

    def sqrt(self):
        return I(self.l.sqrt().next_minus(), self.u.sqrt().next_plus())

    def short(self, n=13):
        unit = D(10) ** (-n)
        a = self.l.quantize(unit, rounding=ROUND_FLOOR)
        b = self.u.quantize(unit, rounding=ROUND_CEILING)
        return f"[{a},{b}]"


def box(x):
    return x if isinstance(x, I) else I(x)


@lru_cache(maxsize=8192)
def kernel_point(x):
    """L(x) and L'(x); only endpoint evaluations needed by monotonicity."""
    if x == 0:
        return I(1), I(".5")
    t = I(x)
    e = (-t).exp()
    d = 1 - e
    return t / d, (d - t*e) / (d*d)


def kernel(t):
    a, b = kernel_point(t.l)
    c, d = kernel_point(t.u)
    return I(a.l, c.u), I(b.l, d.u)


def second(t):
    """L''(t), used only on intervals not containing 0."""
    e = (-t).exp()
    d = 1 - e
    return e * ((t-2)+(t+2)*e)/(d*d*d)


def bisect(lo, hi, fun, n=88):
    """Only sign-certified brackets are used. fun is decreasing in sign."""
    a, b = D(lo), D(hi)
    assert fun(I(a)).l > 0 and fun(I(b)).u < 0
    for _ in range(n):
        mid = (a+b)/2
        v = fun(I(mid))
        if v.l > 0:
            a = mid
        elif v.u < 0:
            b = mid
        else:
            raise ArithmeticError("uncertain sign")
    return I(a, b)


class Case:
    def __init__(self, r, m):
        self.r, self.m = r, m = I(r), I(m)
        self.b = b = -(1-r).ln()
        self.d = d = -(1-m).ln()
        self.U = b/d
        self.star = b/(b/r-1)
        self.A = m*self.U-r
        self.RU = self.A/(self.U-r)
        self.pU = self.p(self.U)
        self.M = self.p(self.star)
        assert (self.U-self.star).l > 0 and (self.M-self.RU).l > 0

    def p(self, x):
        y = self.b/x
        return 1-(1+y)*(-y).exp()

    def gain(self, x):
        return x*(1-(-self.b/x).exp())-self.r

    def H(self, x):
        return self.gain(x)-(x-self.r)*self.p(x)

    def join(self, eff):
        lo = self.U.u
        def f(x):
            return -self.A*self.p(x) - eff*(self.H(x)-self.A)
        v = bisect(lo, 3*lo, f)
        g = (1-self.r)*self.gain(v)/(v-self.r)
        return v, g

    def compare(self, t, R, deriv=False):
        """W(t)>=0 iff the fixed-price chord efficiency is <= R (s>R)."""
        r = self.r
        a, ap = kernel(t)
        g = kernel(-t)[1]
        s = (self.pU/g).sqrt()
        if s.l > r.u:
            return None
        if s.u >= 1 or s.l <= R.u:
            raise ZeroDivisionError()
        h = t+a*s/(1-s)
        T = a*s/(s-R)-t
        u = r*T-(1-r)*h
        m, mp = kernel(u)
        if not deriv:
            return T-m, s
        sp = s*second(-t)/(2*g)
        hp = 1+ap*s/(1-s)+a*sp/((1-s)*(1-s))
        Tp = ap*s/(s-R)-a*R*sp/((s-R)*(s-R))-1
        return (1-r*mp)*Tp+(1-r)*mp*hp

    def upper(self, bound, same=False):
        """Cover every t with s<=r. W starts at zero for bound=R(U)."""
        start = (-self.d).l
        stop = D(1)
        while (self.pU/kernel(-I(stop))[1]).sqrt().l <= self.r.u:
            stop *= 2
        work = [(start, stop, 0)]
        n, depth = 0, 0
        while work:
            a, b, k = work.pop()
            n += 1
            depth = max(depth, k)
            assert k < 80
            t = I(a,b)
            try:
                result = self.compare(t, bound)
                if result is None or result[0].l > 0:
                    continue
                slope = self.compare(t, bound, True)
                if slope.l > 0:
                    # The only possible equality here is at the true -d.
                    if same and a <= (-self.d).u:
                        continue
                    if self.compare(I(a), bound)[0].l > 0:
                        continue
                if slope.u < 0:
                    end = self.compare(I(b), bound)
                    if end is not None and end[0].l > 0:
                        continue
            except ZeroDivisionError:
                pass
            mid = (a+b)/2
            work.extend([(a, mid, k+1), (mid, b, k+1)])
        return n, depth


def threshold(r, m, bracket=None):
    c = Case(r,m)
    print(f"r={r}, m={m}, U={c.U.short()}, u*={c.star.short()}")
    vmax, gc = c.join(c.M)
    gu = (1-c.r)*c.RU
    print(f"R(U)={c.RU.short()}, gc={gc.short()}, gU={gu.short()}")
    if bracket is None:
        n, depth = c.upper(c.RU, True)
        print(f"Me = R(U), gd = ge = gU. Coverage tree: {n} nodes, depth {depth}.\n")
    else:
        low, high, point = map(I, bracket)
        assert (low-c.RU).l > 0 and (c.M-high).l > 0
        W, s = c.compare(point, low)
        assert W.u < 0 and (c.r-s).l > 0 and (point+c.d).l > 0
        n, depth = c.upper(high)
        print(f"W({point.l};{low.l})={W.short()}, s={s.short()}")
        print(f"Me lies in ({low.l},{high.u}]. Coverage tree: {n} nodes, depth {depth}.")
        vl, gd1 = c.join(low)
        vh, gd2 = c.join(high)
        ge = (1-c.r)*I(low.l, high.u)
        print(f"gd={I(gd2.l,gd1.u).short()}, ge={ge.short()}")
        if r == ".99" and m == ".5":
            g = I(".0044")
            assert (g-gu).l > 0 and (ge-g).l > 0
            def line(v):
                return (g-(1-c.r)*c.p(v))*c.A/(c.H(v)*g)
            print("At g=.0044, q/g lower lines: old",line(vmax).short(),
                  "new (using upper bound on Me)",line(vh).short())
        print()
    return c


class Unit:
    def __init__(self, r, z):
        self.z = z
        self.k = r*kernel(-z)[0]/(1-r)
        self.h = self.k-z
        assert self.h.l > 0

    def power(self, x):
        L, dL = kernel(self.k/x-self.h)
        f = self.k/(self.h+L)
        s = f/x
        return f, s*s*dL

    def optimum(self, price):
        return bisect(".981","1" if self.z.u < 0 else "8",lambda x:self.power(x)[1]-price)

    def cap(self, m):
        return bisect("1","8",lambda x:self.power(x)[0]-x*m)


def witness(c, params=("4.605","3.285","-200"), price=".14", trial=".13577", limit=".999781"):
    """Exact g via implicit weights. Trial dual price certifies q upper bound."""
    r, m = c.r, c.m
    g, p, z = I(".0044"), I(price), I(trial)
    units = [Unit(r,I(a)) for a in params]
    x = [a.optimum(p) for a in units]
    B = [a.power(v)[0]-r for a,v in zip(units,x)]
    det = (x[0]-x[2])*(B[1]-B[2])-(x[1]-x[2])*(B[0]-B[2])
    u = ((1-x[2])*(B[1]-B[2])-(g-B[2])*(x[1]-x[2]))/det
    v = ((g-B[2])*(x[0]-x[2])-(1-x[2])*(B[0]-B[2]))/det
    w = [u,v,1-u-v]
    assert all(a.l > 0 for a in w)
    assert (r+B[0]-m*x[0]).u < 0
    y = [units[0].cap(m), units[1].optimum(z), units[2].optimum(z)]
    assert (units[0].power(y[0])[1]-z).l > 0
    assert all((a.power(t)[0]-m*t).l > 0 for a,t in zip(units[1:],y[1:]))
    d = [a.power(t)[0]-r-z*(t-1) for a,t in zip(units,y)]
    q_bound = sum(a*b for a,b in zip(w,d))
    assert (q_bound/g).u < D(limit)
    print(f"Three positive finite units, z_nom={params}, p={price}, g=.0044 exact.")
    print("Unrestricted multipliers:",*[a.short() for a in x])
    print("Weights by exact moment equations:",*[a.short() for a in w])
    print(f"At trial price {trial}, dual certificate q/g <=",(q_bound/g).short())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    threshold(".7",".35")
    threshold(".9",".3")
    c = threshold(".99",".5",(".4705495475",".4705495477","1.61409839"))
    witness(c)
    witness(c, ("4.60517","3.29267","-200000"), ".13552", ".12864", ".999507")
    print("PASS")
