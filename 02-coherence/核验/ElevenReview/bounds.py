"""From TenReview/geometry.py, with repeated atanh argument reduction. Python >= 3.10."""
from fractions import Fraction as F
from math import comb, factorial, isqrt
from functools import lru_cache
from pathlib import Path
SRC=Path(__file__).resolve().parents[1]/"ElevenState"

def check(ok,*what):
    if not ok:
        raise ArithmeticError(what)

S=2**72

class I:
    __slots__=('a','b')
    def __init__(self,a,b):
        check(type(a) is type(b) is int and a<=b)
        self.a,self.b=a,b
    def __neg__(x): return I(-x.b,-x.a)
    def __add__(x,y):
        y=iv(y)
        return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __sub__(x,y): return x+-iv(y)
    def __rsub__(x,y): return iv(y)+-x
    def __mul__(x,y):
        y=iv(y)
        a,b,c,d=x.a,x.b,y.a,y.b
        r=(a*c,a*d,b*c,b*d)
        return I(min(r)//S,-((-max(r))//S))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=iv(y)
        check(y.a>0,y)
        return I(x.a*S//(y.b if x.a>=0 else y.a),
                 -((-x.b*S)//(y.a if x.b>=0 else y.b)))
    def __rtruediv__(x,y): return iv(y)/x
    def __repr__(self):return f"[{self.a/S:.12g}, {self.b/S:.12g}]"
    def sqrt(x):
        check(x.a>=0,x)
        return I(isqrt(x.a*S),isqrt(x.b*S)+1)
    def pos(x):return I(max(x.a,0),max(x.b,0))
    def sq(x):return (x*x).pos()
def iv(x):
    if type(x) is I:return x
    if type(x) is F:return iv(x.numerator)/x.denominator
    return I(x*S,x*S)
def q(a,b=1):return iv(a)/b
def positive(*args):check(all(iv(x).a>0 for x in args),args)

def atan(k):
    n=21
    v=sum(F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(n))
    check((2*n+1)*k**(2*n+1)>S)
    return iv(v)+I(-1,1)
pi=16*atan(5)-4*atan(239)
positive(pi-3,iv(22)-7*pi)
@lru_cache(None)
def sin_bound(t):
    # Input t/S is an angle, reduced to [-2,2], in radians.
    check(-2*S<t<2*S and 2**32*S<factorial(32))
    z=I(t,t);s=z.sq();a=iv(1)
    for j in range(31,2,-2):
        a=1-a*s/(j*(j-1))
    return z*a+I(-1,1)
def sin(x):
    x=iv(x)
    mid=(x.a+x.b)//2
    e=x.b-mid
    return sin_bound(mid)+I(-e,e)
def cos(x):return sin(pi/2-x)

@lru_cache(None)
def sn(k,n):
    r=k%(2*n)
    if r>n:return -sn(r-n,n)
    return sin(pi*min(r,n-r)/n)
def cs(k,n):return sn(n+2*k,2*n)

def atanh(x):
    # 2^k times atanh of the repeatedly halved argument, with a positive tail.
    positive(x,1-x)
    t=x; mult=1
    while 2*t.b>S:
        t=t/(1+(1-t.sq()).sqrt())
        mult*=2
        check(mult<=64)
    N=48
    check(4*mult*S < 3*(2*N+1)*2**(2*N+1))
    a=iv(0)
    for j in reversed(range(N)):a=q(1,2*j+1)+t.sq()*a
    return mult*t*a+I(0,1)
def uv(x,beta,gamma=0):
    beta=iv(beta);gamma=iv(gamma)
    f=atanh(x)-gamma*x
    g=1/(1-x.sq())-gamma
    u=2*(iv(beta)/g).sqrt()*f/x
    v=beta*(x*g-f)/(2*x.sq()*g)
    positive(u,v)
    return u,v

def bernstein5(coeff,depth=0):
    # Strict positivity on [0,1]. Nonpositive endpoint asks for an angle split.
    if min(coeff)>0:return True
    if depth>=12 or coeff[0]<=0 or coeff[-1]<=0:return False
    lo,hi=[],[]
    for i in range(6):
        lo.append(coeff[0]);hi.append(coeff[-1])
        coeff=[(u+v)//2 for u,v in zip(coeff,coeff[1:])]
    return bernstein5(lo,depth+1) and bernstein5(hi[::-1],depth+1)
