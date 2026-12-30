"""Outward rational intervals, elementary functions, 2-variable derivatives.
Uses the same 10^-54 integer grid and the exponential proof in the earlier
price-envelope audit. No machine float is accepted as an endpoint.
"""
from pathlib import Path
from functools import lru_cache
from math import sqrt, exp as fexp
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'联合边界复核'))
from rational import I, raw, region, val, S as G, exp, exp1, L1, bisect, r, m, b, U, A, RU, pU

def mid(i): return raw((i.l+i.u)//2)
def width(i): return i.u-i.l
def size(i): return raw(max(-i.l,i.u))
def span(i,j): return raw(i.l,j.u)
def cut(i):
    j=mid(i)
    assert i.l<j.l<i.u
    return span(i,j),span(j,i)

# The four moments int_0^1 x^j exp(t x) dx increase with t. For a small
# neighborhood of the origin, Taylor terms can also be bounded directly.
@lru_cache(maxsize=24000)
def moments(n):
    if abs(n)<G//16:
        a=[I(0)]*4
        p=I(1)
        t=raw(n)
        for i in range(33):
            for j in range(4): a[j]=a[j]+p/(i+j+1)
            p=p*t/(i+1)
        err=raw(-1,1) # 2 / (16^33 33!) < 10^-54
        return tuple(v+err for v in a)
    t=raw(n)
    e=exp1(n)
    a=[(e-1)/t]
    for i in range(1,4): a.append((e-i*a[-1])/t)
    return tuple(a)

@lru_cache(maxsize=50000)
def point(n):
    """N(t)=L(-t), N'(t)=-L'(-t). Avoid cancellation at tiny t."""
    if 0<abs(n)<10**43:
        a,b,*_=moments(n)
        return 1/a,-b/(a*a)
    k,w=L1(-n)
    return k,-w

def Nvals(t,order=0):
    """Value and first 1..3 derivatives. Uses monotonicity of N and N'."""
    if order>=2 and t.u<=-G//3:
        # N(t)=N(-t)-t avoids dependent cancellation in tiny L.
        v=Nvals(-t,order)
        z,d=Nvals(t)
        return (z,d,v[2]) if order==2 else (z,d,v[2],-v[3])
    k,q=point(t.l)
    n,p=point(t.u)
    z=span(n,k)
    d=span(q,p)
    if order<2:return z,d
    # Evaluate d^2N and d^3N via exp moments. A shorter identity holds off zero.
    if t.l>=G//3 or t.u<=-G//3:
        # N'=N*((1-N)/t-1), differentiate as a product.
        u=(1-z)/t-1
        du=-(d+u+1)/t
        d2=d*u+z*du
        if order==2:return z,d,d2
        d3=d2*u+2*d*du-z*(d2+2*du)/t
        return z,d,d2,d3
    _,_,a2,a3=[span(a,b) for a,b in zip(moments(t.l),moments(t.u))]
    d2=2*d*d/z-z*z*a2
    if order==2:return z,d,d2
    d3=(6*d*d2-6*d*d*d/z)/z-z*z*a3
    return z,d,d2,d3

def E0(t):
    return span(moments(t.l)[0],moments(t.u)[0])

def marginal(d):
    return 1-(1+d)*exp(-d)

@lru_cache(maxsize=42000)
def inverse_at(k):
    """Inverse d in [0,1] of 1-(1+d)exp(-d). Float only seeds an integer bracket."""
    assert 0<k<G//5
    p=k/G
    x=sqrt(2*p)
    for _ in range(7):
        x-= (1-(1+x)*fexp(-x)-p)/(x*fexp(-x))
    t=raw(int(x*G))
    c=raw(k)
    for _ in range(2):
        y=exp(-t)
        t=mid(t- (1-(1+t)*y-c)/(t*y))
    w=10**15
    lo,hi=raw(t.l-w),raw(t.u+w)
    if lo.l>0 and hi.u<G and marginal(lo).u<k<marginal(hi).l:
        return span(lo,hi)
    return bisect(0,1,lambda x:c-marginal(x),127)

def inverse(v):
    return span(inverse_at(v.l),inverse_at(v.u))


class Jet(I):
    """Intervals for value, gradient, and optionally (ee,et,tt)."""
    __slots__=('v','g','h')
    def __init__(self,v,g,h=None):
        self.v,self.g,self.h=v,g,h
        self.l,self.u=v.l,v.u
    @staticmethod
    def e(v,second=False):return Jet(v,(I(1),I(0)),(I(0),)*3 if second else None)
    @staticmethod
    def t(v,second=False):return Jet(v,(I(0),I(1)),(I(0),)*3 if second else None)
    def __neg__(self):
        return Jet(-self.v,tuple(-x for x in self.g),tuple(-x for x in self.h) if self.h else None)
    def __add__(self,y):
        if not isinstance(y,Jet):return Jet(self.v+y,self.g,self.h)
        a,b=self.g;c,d=y.g
        h=tuple(i+j for i,j in zip(self.h,y.h)) if self.h else None
        return Jet(self.v+y.v,(a+c,b+d),h)
    __radd__=__add__
    def __sub__(self,y):return self+(-val(y))
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        a,b=self.g; v=self.v
        if not isinstance(y,Jet):
            return Jet(v*y,(a*y,b*y),tuple(h*y for h in self.h) if self.h else None)
        c,d=y.g; u=y.v
        h=None
        if self.h:
            e,f,g=self.h;i,j,k=y.h
            h=(e*u+2*a*c+v*i,f*u+a*d+b*c+v*j,g*u+2*b*d+v*k)
        return Jet(v*u,(a*u+v*c,b*u+v*d),h)
    __rmul__=__mul__
    def at(self,q,d,d2=None):
        a,b=self.g
        h=None
        if self.h:
            e,f,g=self.h
            h=(d*e+d2*a*a,d*f+d2*a*b,d*g+d2*b*b)
        return Jet(q,(d*a,d*b),h)
    def inv(self):
        z=1/self.v
        return self.at(z,-z*z,2*z*z*z if self.h else None)
    def __truediv__(self,y):
        return self*y.inv() if isinstance(y,Jet) else self*(1/val(y))
    def __rtruediv__(self,y):return self.inv()*y

def N(t,both=False):
    if not isinstance(t,Jet):
        z,d=Nvals(t)
        return (z,d) if both else z
    depth=1+int(t.h is not None)+int(both)
    u=Nvals(t.v,depth)
    v=t.at(*u[:3])
    if not both:return v
    return v,t.at(*u[1:])

def L(t):
    return N(-t)

def exprel(t):
    if not isinstance(t,Jet):return 1/N(t)
    mm=[span(a,b) for a,b in zip(moments(t.l),moments(t.u))]
    return t.at(*mm[:3])

def d_inverse(p):
    if not isinstance(p,Jet):return inverse(p)
    u=inverse(p.v)
    a=exp(u)/u
    return p.at(u,a,(u-1)*a*a/u if p.h else None)
