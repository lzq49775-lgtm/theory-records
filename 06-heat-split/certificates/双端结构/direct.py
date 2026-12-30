"""Two-dimensional search in the limiting counterflow problem.

Standard library, binary64 diagnostics. Each feasible trial is a candidate
upper bound in exact arithmetic. No numerical lower bound is certified here.
Default: python -B direct.py --r .99 --m .50 --g .0044 --threshold
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from math import exp, expm1, log1p, isfinite, log, inf

def L(t):
    if abs(t)<.001:
        u=t*t
        return 1+t/2+u*(1/12+u*(-1/720+u/30240))
    if t>0:
        return t/(-expm1(-t))
    return t*exp(t)/expm1(t)

def slope(t):
    if abs(t)<.015:
        u=t*t
        return .5+t*(1/6+u*(-1/180+u*(1/5040-u/151200)))
    if t>0:
        a=-expm1(-t)
        return (a-t*exp(-t))/(a*a)
    a=expm1(t)
    return exp(t)*(a-t)/(a*a)

def root(fn,lo,hi):
    """Bracket in increasing sign order."""
    fl,fh=fn(lo),fn(hi)
    if fl==0: return lo
    if fh==0: return hi
    if not fl<0<fh:
        raise ArithmeticError(('bad bracket',lo,hi,fl,fh))
    for _ in range(61):
        mid=(lo+hi)/2
        if not lo<mid<hi: break
        f=fn(mid)
        if f==0: return mid
        if f<0: lo=mid
        else: hi=mid
    return (lo+hi)/2

def marginal(d):
    # The h=0 derivative at x=b/d.
    return (-expm1(-d))**2*slope(d)

def tau(h,s):
    lo=log1p(-s)
    if not h: return lo
    return root(lambda t:t+s/(1-s)*L(t)-h,lo,h)

@dataclass(frozen=True)
class Trial:
    model:object
    d:float
    s:float
    p:float
    X:float
    x:float
    h:float
    k:float
    cap:float
    S0:float
    S:float

    def power(self,w):
        return self.k/(self.h+L(self.k/w-self.h))

    def flows(self,K):
        """All nominal weights, current multipliers and adjusted multipliers."""
        r,a=self.model.r,self.model.a
        t=(K-self.S0)/(self.S-self.S0)
        if not 0<t<1: raise ValueError("Require S0 < g/a < S")
        w0=a*(1-t)/(self.X-r)
        w1=a*t/(self.x-r)
        w2=1-w0-w1
        y=min(self.cap,self.x+(self.X-self.model.U)*w0/w1)
        donor=(1-w0*self.model.U-w1*y)/w2
        return (w0,w1,w2),(self.X,self.x,r),(self.model.U,y,donor)

    def W(self,K):
        """Constrained increment divided by a, including the endpoint values."""
        model=self.model
        if K<=self.S0: return model.A/(self.X-model.r)
        if K>=self.S: return self.S
        t=(K-self.S0)/(self.S-self.S0)
        v=min(self.cap,self.x+(1-t)/t*(self.x-model.r)*(self.X-model.U)/(self.X-model.r))
        return (1-t)*model.A/(self.X-model.r)+t*(self.power(v)-model.r)/(self.x-model.r)

    def transition(self):
        """Earliest strict improvement for this fixed pair, in K units."""
        c=self.model
        if self.S<=c.KU: return inf
        A=(c.m*self.cap-c.r)/(self.x-c.r)
        D=c.A/(self.X-c.r)
        H=(self.S0-self.p)*(self.X-c.r)
        if (A-D)*H<=c.A*(self.S-self.S0):
            return self.S0
        # The second crossing of W-D. Equality at the left endpoint is ignored.
        lo,hi=self.d,c.dU
        for _ in range(54):
            mid=(lo+hi)/2
            if not lo<mid<hi: break
            k=c.secant(mid)
            if self.W(k)>=c.A*mid/(c.b-c.r*mid): lo=mid
            else: hi=mid
        return c.secant(hi)


class Model:
    def __init__(self,r,m):
        if not 0<m<r<1: raise ValueError("Need 0 < m < r < 1")
        self.r,self.m,self.a=r,m,1-r
        self.b,self.dU=-log1p(-r),-log1p(-m)
        self.U=self.b/self.dU
        self.A=m*self.U-r
        self.pU=marginal(self.dU)
        self.dstar=self.b/r-1
        self.star=self.b/self.dstar
        self.M=marginal(self.dstar)
        self.KU=self.secant(self.dU)

    def secant(self,d):
        return (-self.b*expm1(-d)-self.r*d)/(self.b-self.r*d)

    def d_at(self,K):
        if not 0<K<self.M:
            raise ValueError(f"Require 0 < g < {self.M*self.a:.15g}")
        return root(lambda d:self.secant(d)-K,0.,self.dstar)

    def two(self,K):
        t=self.d_at(K)
        return min(K,self.A*t/(self.b-self.r*t))

    @lru_cache(maxsize=45000)
    def trial(self,u,v):
        # u = b/(X d_U). v interpolates s between m and r.
        if not 0<u<1 or not 0<v<1: return None
        s=self.m+(self.r-self.m)*v
        d=u*self.dU
        p=marginal(d)
        t=root(lambda t:p-s*s*slope(-t),log1p(-s),1000.)
        h=t+s/(1-s)*L(t)
        if not h>0: return None
        eta=tau(h,self.r)
        k=h-eta
        c=k/(h-tau(h,self.m))
        x=k/(h-t)
        if not 1<x<c: return None
        X=self.b/d
        S0=self.secant(d)
        S=(x*s-self.r)/(x-self.r)
        return Trial(self,d,s,p,X,x,h,k,c,S0,S)

    def optimize(self,K=None,n=39):
        """Grid + local pattern search, not a proof of global optimality."""
        if self.U<=self.star: return inf,None
        target=self.KU if K is None else max(K,self.KU)
        if K is not None and K<self.KU:
            top=self.d_at(K)/self.dU
        else: top=1.
        def eval2(u,v):
            if u>=top or u<1e-10: return inf
            z=self.trial(u,v)
            if z is None or z.S<=target: return inf
            if K is not None:
                if z.S0>=K: return inf
                return z.W(K)
            return z.transition()
        grid=[i/n for i in range(1,n)]+[10**-i for i in (2,3,4,6)]+[1-10**-i for i in (2,3,4,6)]
        a=sorted((eval2(u*top,v),u*top,v) for u in grid for v in grid)
        if not isfinite(a[0][0]): return inf,None
        best=a[0]
        for val,u,v in a[:8]:
            if not isfinite(val): break
            step=1/n
            for _ in range(240):
                tests=((eval2(u+i*step*top,v+j*step),u+i*step*top,v+j*step)
                       for i in (-1,0,1) for j in (-1,0,1) if i or j)
                new=min(tests)
                if new[0]<val: val,u,v=new
                else: step*=.5
                if step<2e-9:break
            best=min(best,(val,u,v))
        return best[0],self.trial(*best[1:])

def describe(z):
    print("p=%.12g  h=%.12g  s=%.12g  S0=%.12g  S=%.12g"%(z.p,z.h,z.s,z.S0,z.S))

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for key,f in (('r',.99),('m',.5),('g',.0044)):
        ap.add_argument('--'+key,type=float,default=f)
    ap.add_argument('--grid',type=int,default=39)
    ap.add_argument('--threshold',action='store_true')
    args=ap.parse_args()
    c=Model(args.r,args.m)
    K=args.g/c.a
    two=c.two(K)
    print("Diagnostic only. Positive finite devices need not reach these limiting values.")
    print("Two-unit retention",two/K)
    Y,z=c.optimize(K,args.grid)
    if z is not None and Y<two:
        print("Three-unit candidate retention",Y/K,"q =",Y*c.a)
        describe(z)
        for label,items in zip(("weights","free","constrained"),z.flows(K)):
            print(label,*("%.13g"%x for x in items))
    else:
        print("No strict improvement located. This search cannot certify equality.")
    if args.threshold and c.U>c.star:
        b,q=c.optimize(None,args.grid)
        print("Two-unit zero-loss threshold g_U =",c.KU*c.a)
        if q is not None:
            print("Candidate transition g_b (floating point)",c.a*b)
            describe(q)
        else:print("No transition found in the sample.")
