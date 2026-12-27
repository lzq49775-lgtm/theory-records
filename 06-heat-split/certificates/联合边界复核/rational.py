"""Fixed-point rational enclosures. Integer arithmetic, no floating elementary functions."""
from fractions import Fraction
from functools import lru_cache
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O")
S = 10**54
assert 2*S < 8**37 * factorial(37)
assert S < 2**512


class I:
    """Closed interval [l/S,u/S]. Use I(value) or raw(l,u)."""
    __slots__ = ('l', 'u')

    def __init__(self, v):
        if isinstance(v, int):
            self.l = self.u = v*S
        elif isinstance(v, str):
            y = Fraction(v)*S
            self.l, self.u = y.numerator//y.denominator, -((-y.numerator)//y.denominator)
        else:
            raise TypeError(type(v))

    def __neg__(self):
        return raw(-self.u, -self.l)

    def __add__(self, v):
        v = val(v)
        return raw(self.l+v.l, self.u+v.u)
    __radd__ = __add__

    def __sub__(self, v):
        return self + (-val(v))

    def __rsub__(self, v):
        return val(v) + (-self)

    def __mul__(self, v):
        v = val(v)
        a, b, c, d = self.l*v.l, self.l*v.u, self.u*v.l, self.u*v.u
        return raw(min(a,b,c,d)//S, -((-max(a,b,c,d))//S))
    __rmul__ = __mul__

    def __truediv__(self, v):
        v = val(v)
        if v.l <= 0 <= v.u:
            raise ZeroDivisionError()
        ns = S*S
        return self * raw(ns//v.u, -((-ns)//v.l))

    def __rtruediv__(self, v):
        return val(v)/self

    def fmt(self, digits=15):
        def show(n):
            return ('-' if n < 0 else '') + str(abs(n)//10**digits) + '.' + str(abs(n)%10**digits).zfill(digits)
        return '['+show((self.l*10**digits)//S)+','+show(-((-self.u*10**digits)//S))+']'


def val(v):
    return v if isinstance(v,I) else I(v)


def raw(l, u=None):
    a = object.__new__(I)
    a.l, a.u = l, l if u is None else u
    assert a.l <= a.u
    return a


def region(l, u):
    return raw(val(l).l, val(u).u)


@lru_cache(maxsize=25000)
def exp1(t):
    if t <= -512*S:                     # exp(-512)<2^-512
        return raw(0,1)
    if t < 0:
        return 1/exp1(-t)
    factor = 1
    while 8*t > S*factor:
        factor *= 2
    # exp(y), y=t/(S*factor) in [0,1/8]. Tail after 36 < 1/S.
    a = b = lo = hi = S
    for j in range(1,37):
        d = j*S*factor
        a = a*t//d
        b = -((-b*t)//d)
        lo += a
        hi += b
    hi += 1
    while factor > 1:
        lo = lo*lo//S
        hi = -((-hi*hi)//S)
        factor //= 2
    return raw(lo,hi)


def exp(t):
    return raw(exp1(t.l).l, exp1(t.u).u)


@lru_cache(maxsize=25000)
def L1(t):
    """L and L' using only exp(-abs(t)); stable even for the extreme donor."""
    if t == 0:
        return I(1), I('.5')
    y = raw(abs(t))
    e = exp1(-abs(t))
    d = 1-e
    k, kp = y*e/d, e*(y-1+e)/(d*d)       # L(-y), L'(-y)
    return (y+k, 1-kp) if t > 0 else (k,kp)


def kernel(t):
    k, p = L1(t.l)
    n, q = L1(t.u)
    return raw(k.l,n.u),raw(p.l,q.u)      # monotone on the entire real axis


def bisect(lo, hi, fun, n):
    a, b = val(lo).l, val(hi).u
    assert fun(raw(a)).l>0 and fun(raw(b)).u<0
    for _ in range(n):
        x = (a+b)//2
        result = fun(raw(x))
        if result.l>0:
            a = x
        elif result.u<0:
            b = x
        else:
            raise ArithmeticError("unresolved bisection sign")
    return raw(a,b)


r, m, g = I('.99'), I('.5'), I('.0044')
b = bisect(4,5,lambda t:100-exp(t),128)
d = bisect(0,1,lambda t:2-exp(t),128)
U = b/d
A = m*U-r
pU = 1-(1+d)/2
RU = A/(U-r)

