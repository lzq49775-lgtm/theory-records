"""Independent integer intervals, moments and Taylor coefficients. Standard library only."""
from fractions import Fraction
from functools import lru_cache
from math import factorial, exp as guess_exp, sqrt

if not __debug__:
    raise RuntimeError("Run without -O")
G = 10**92
E_TERMS, M_TERMS = 45, 27
assert 2*G < 32**(E_TERMS+1)*factorial(E_TERMS+1)
assert 2*G < 1000**(M_TERMS+1)*factorial(M_TERMS+1)


class I:
    __slots__ = ("l", "h")
    def __init__(self, l, h):
        assert type(l) is int and type(h) is int and l <= h
        self.l, self.h = l, h
    def __neg__(self):
        return I(-self.h, -self.l)
    def __add__(self, y):
        if isinstance(y, A): return NotImplemented
        y = num(y)
        return I(self.l+y.l, self.h+y.h)
    __radd__ = __add__
    def __sub__(self, y): return self+(-y)
    def __rsub__(self, y): return (-self)+y
    def __mul__(self, y):
        if isinstance(y, A): return NotImplemented
        y = num(y)
        p = self.l*y.l, self.h*y.l, self.l*y.h, self.h*y.h
        return I(min(p)//G, -(-max(p)//G))
    __rmul__ = __mul__
    def inv(self):
        if self.l <= 0 <= self.h: raise ZeroDivisionError
        return I(G*G//self.h, -((-G*G)//self.l))
    def __truediv__(self,y):
        if isinstance(y, A): return NotImplemented
        return self*num(y).inv()
    def __rtruediv__(self,y): return self.inv()*y
    def scale(self): return max(-self.l,self.h)
    def mid(self): return pt((self.l+self.h)//2)
    def width(self): return self.h-self.l
    def show(self, n=11):
        def f(x):
            a, b = divmod(abs(x),10**n)
            return ("-" if x<0 else "")+f"{a}.{b:0{n}d}"
        return "["+f(self.l*10**n//G)+", "+f(-((-self.h*10**n)//G))+"]"


def num(s):
    if isinstance(s, I): return s
    if type(s) is int: return pt(G*s)
    assert type(s) is str
    x = Fraction(s)*G
    return I(x.numerator//x.denominator,-(-x.numerator//x.denominator))


def pt(x): return I(x,x)
def seg(l,h): return I(num(l).l,num(h).h)
def val(x): return x.c if isinstance(x,A) else x
def sym(rad): return I(-rad,rad)
O, U1 = pt(0),pt(G)


# A second order polynomial in n variables. The coefficients of dx_i^2
# are HALF the corresponding second derivatives. Linear mode uses no Q.
class A:
    __slots__ = ("c","d","Q")
    def __init__(self,c,d,Q=None):
        self.c,self.d,self.Q = c,d,Q
    @classmethod
    def axis(cls,x,i,n=2,second=False):
        return cls(x,tuple(U1 if i==j else O for j in range(n)),
                   (O,)*(n*(n+1)//2) if second else None)
    def pairs(self):
        return ((i,j) for j in range(len(self.d)) for i in range(j+1))
    def __neg__(self):
        return self*(-1)
    def __add__(self,y):
        if not isinstance(y,A): return A(self.c+y,self.d,self.Q)
        assert len(self.d)==len(y.d) and bool(self.Q)==bool(y.Q)
        return A(self.c+y.c,tuple(x+t for x,t in zip(self.d,y.d)),
                 tuple(x+t for x,t in zip(self.Q,y.Q)) if self.Q else None)
    __radd__ = __add__
    def __sub__(self,y): return self+(-y)
    def __rsub__(self,y): return (-self)+y
    def __mul__(self,y):
        if not isinstance(y,A):
            return A(self.c*y,tuple(v*y for v in self.d),
                     tuple(v*y for v in self.Q) if self.Q else None)
        assert len(self.d)==len(y.d) and bool(self.Q)==bool(y.Q)
        d = tuple(x*y.c+t*self.c for x,t in zip(self.d,y.d))
        q = None
        if self.Q:
            q = tuple(x*y.c+t*self.c+self.d[i]*y.d[j]+
                      (self.d[j]*y.d[i] if i!=j else O)
                      for x,t,(i,j) in zip(self.Q,y.Q,self.pairs()))
        return A(self.c*y.c,d,q)
    __rmul__ = __mul__
    def compose(self,f,df,ddf=None):
        q = None
        if self.Q:
            half = ddf/2
            q = tuple(df*x+(half if i==j else ddf)*self.d[i]*self.d[j]
                      for x,(i,j) in zip(self.Q,self.pairs()))
        return A(f,tuple(df*x for x in self.d),q)
    def inv(self):
        z = 1/self.c
        return self.compose(z,-z*z,2*z*z*z if self.Q else None)
    def __truediv__(self,y):
        if isinstance(y,A): return self*y.inv()
        return self*num(y).inv()
    def __rtruediv__(self,y): return self.inv()*y
    def hess(self):
        return tuple((2*x if i==j else x) for x,(i,j) in zip(self.Q,self.pairs()))


@lru_cache(maxsize=80000)
def ep(t):
    """exp(t/G). Reduced argument inside [0,1/32]. Horner with outward rounding."""
    if t < 0: return ep(-t).inv()
    assert t < 256*G
    shifts = max(0,(32*t//G).bit_length())
    scale = G << shifts
    assert 32*t <= scale
    l = h = G
    for i in range(E_TERMS,0,-1):
        l = G + t*l//(scale*i)
        h = G - ((-t*h)//(scale*i))
    h += 1
    for _ in range(shifts):
        l,h = (l*l)//G, -((-h*h)//G)
    return I(l,h)


def exp(t):
    v = val(t)
    u = I(ep(v.l).l,ep(v.h).h)
    return t.compose(u,u,u) if isinstance(t,A) else u


@lru_cache(maxsize=50000)
def moments(t):
    """Derivatives 0...3 of (exp(t)-1)/t, evaluated at argument t/G."""
    z = pt(t)
    if abs(t)>=G//1000:
        e = ep(t)
        out = [(e-1)/z]
        for j in (1,2,3): out.append((e-j*out[-1])/z)
        return tuple(out)
    out = []
    for j in range(4):
        u = O
        for i in range(M_TERMS,-1,-1): u = U1/(i+j+1)+u*z/(i+1)
        out.append(u+sym(1))
    return tuple(out)


def rel(t,j=0):
    a = moments(val(t).l)
    b = moments(val(t).h)
    r = I(a[j].l,b[j].h)
    if isinstance(t,A):
        return t.compose(r,I(a[j+1].l,b[j+1].h),I(a[j+2].l,b[j+2].h))
    return r


@lru_cache(maxsize=40000)
def kernel_at(t):
    a,b,c,d = moments(t)
    n = 1/a
    nd = -b*n*n
    return n, nd


def kernel(t,pair=False):
    # N decreasing, N' increasing, N'' and N''' by multiplying N(t)*rel(t)=1.
    a,b = kernel_at(val(t).l),kernel_at(val(t).h)
    n = I(b[0].l,a[0].h)
    d = I(a[1].l,b[1].h)
    if not isinstance(t,A): return (n,d) if pair else n
    r = val(t)
    dd = ddd = None
    if pair or t.Q:
        b,c = rel(r,1),rel(r,2)
        dd = -(n*c+2*d*b)*n
        if t.Q and pair: ddd = -(n*rel(r,3)+3*d*c+3*dd*b)*n
    out = t.compose(n,d,dd)
    return (out,t.compose(d,dd,ddd)) if pair else out


def increasing_root(l,h,func,n=263):
    x,y = num(l).l,num(h).h
    assert func(pt(x)).h<0 and func(pt(y)).l>0
    for _ in range(n):
        mid = (x+y)//2
        test = func(pt(mid))
        if test.h<0: x=mid
        elif test.l>0: y=mid
        else: raise ArithmeticError("indeterminate sign")
    return I(x,y)


def price(t): return 1-(1+t)*exp(-t)


@lru_cache(maxsize=65000)
def inv_price(k,fine):
    """A float is only a proposal. Certify both signs, then enclose by interval Newton."""
    assert 0<k<G//4
    p = k/G
    x = sqrt(2*p)
    for _ in range(6):
        x -= (1-(1+x)*guess_exp(-x)-p)/(x*guess_exp(-x))
    d = pt(round(x*G))+sym(10**81)
    if not (0<d.l<d.h<G and price(pt(d.l)).h<k<price(pt(d.h)).l):
        return increasing_root(0,1,lambda z:price(z)-pt(k))
    for _ in range(4 if fine else 1):
        c = d.mid()
        u = c-(price(c)-pt(k))/(d*exp(-d))
        d = I(max(d.l,u.l),min(d.h,u.h))
    if fine: assert d.width()<10**10
    return d


def invert(p,fine):
    c = val(p)
    d = I(inv_price(c.l,fine).l,inv_price(c.h,fine).h)
    if not isinstance(p,A): return d
    v = d*exp(-d)
    return p.compose(d,1/v,-(1-d)*exp(-d)/(v*v*v) if p.Q else None)
