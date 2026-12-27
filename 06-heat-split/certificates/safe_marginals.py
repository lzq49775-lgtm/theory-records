"""Certified point-data calculations for the AMTD and counterflow notes.

Standard library only, Python 3.10+. Give integers, fractions or decimal strings
for the exact input convention. A float denotes its exact binary value.
A returned pair bounds the true value from outside, including end points.
This is not an uncertainty model for thermometers and does not actuate a plant.
"""
from fractions import Fraction as Q
from dataclasses import dataclass
from functools import lru_cache

ZERO=Q(0)
ONE=Q(1)

def scaled(a,b):
    l,h=b
    return (a*l,a*h) if a>=0 else (a*h,a*l)

def plus(a,b):
    return a[0]+b[0],a[1]+b[1]

def difference(a,b):
    return a[0]-b[1],a[1]-b[0]

def sign(box):
    if box[0]>0:return 1
    if box[1]<0:return -1
    if box[0]==box[1]==0:return 0
    return None

def display(b,digits=18):
    """Outward rounding to a fixed number of places."""
    if digits<0:raise ValueError("negative number of places")
    def fmt(n):
        s="-" if n<0 else ""
        whole,part=divmod(abs(n),10**digits)
        return s+str(whole)+(f".{part:0{digits}d}" if digits else "")
    return "["+fmt((b[0]*10**digits).__floor__())+", "+fmt((b[1]*10**digits).__ceil__())+"]"

@lru_cache(maxsize=12)
def _local_log(u,n):
    if not 1<=u<=2:raise ValueError("argument outside [1,2]")
    if u==1:return (ZERO,ZERO)
    t=(u-1)/(u+1)
    p=t
    s=ZERO
    for j in range(n):
        s+=p/(2*j+1)
        p*=t*t
    return 2*s,2*s+2*p/((2*n+1)*(1-t*t))

def log_bounds(q,n=40):
    q=Q(q)
    if q<=0 or n<1:raise ValueError("positive log argument and series length required")
    if q<1:return scaled(-1,log_bounds(1/q,n))
    k=q.numerator.bit_length()-q.denominator.bit_length()
    if q<1<<k:k-=1
    return plus(_local_log(q/(1<<k),n),scaled(k,_local_log(Q(2),n)))

def slope_bounds(q,n=40):
    """L'(log q). Avoid division by a small logarithm near q=1."""
    q=Q(q)
    if q<=0 or n<1:raise ValueError("positive terminal ratio and series length required")
    if Q(1,2)<=q<=2:
        if q<1:return difference((ONE,ONE),slope_bounds(1/q,n))
        t=(q-1)/(q+1)
        p=t
        s=Q(1,2)
        for j in range(n):
            s+=p/((2*j+1)*(2*j+3))
            p*=t*t
        return s,s+p/((2*n+1)*(2*n+3)*(1-t*t))
    b=scaled(q/(q-1)**2,difference((q-1,q-1),log_bounds(q,n)))
    return max(ZERO,b[0]),min(ONE,b[1])

@dataclass(frozen=True)
class Reading:
    hot_in: object
    cold_out: object
    price: object=1
    hot_out: object|None=None

@dataclass(frozen=True)
class Audit:
    original: Q
    corrected: Q
    amtd_marginal: Q
    counterflow_marginal: tuple
    free_stages: tuple

def scores(rows,n=40):
    """Any subset of hot outlets may be known.
    With a free stage of nonzero weight, its extreme values are limits.
    """
    if n<1:raise ValueError("positive series length required")
    prev=last=S=P=C=ZERO
    data=[]
    for i,obs in enumerate(rows,1):
        H,u,p=map(Q,(obs.hot_in,obs.cold_out,obs.price))
        if not prev<u<H:raise ValueError(f"stage {i} needs cold in < cold out < hot in")
        D=H-prev
        r=(u-prev)/D
        last=r*(u+prev-last)
        b=r*(u+prev-S)
        P+=p*last
        C+=p*b
        S+=b
        if obs.hot_out is None:
            f=(ZERO,r*r*slope_bounds(1/(1-r),n)[1])
        else:
            h=Q(obs.hot_out)
            if not prev<h<H:raise ValueError(f"invalid hot outlet at stage {i}")
            f=scaled(r*r,slope_bounds((h-prev)/(H-u),n))
        data.append((i,p,prev,r,D,f,obs.hot_out is None))
        prev=u
    if not data:raise ValueError("empty branch")
    lam=nextp=nextr=ZERO
    limits=(ZERO,ZERO)
    free=[]
    for i,p,t,r,D,f,missing in reversed(data):
        lam=p-nextp+(1-nextr)*lam
        limits=plus(limits,scaled(lam,plus((r*t,r*t),scaled(D,f))))
        if missing and lam:free.append(i)
        nextp,nextr=p,r
    return Audit(P,C,C/2,limits,tuple(reversed(free)))

def _root(a,k):
    """Exact positive integer kth root, or None if impossible."""
    if k==1 or a==1:return a
    if k>=a.bit_length():return None
    lo=1
    hi=1<<((a.bit_length()+k-1)//k)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k<=a:lo=m
        else:hi=m
    return lo if lo**k==a else None

def _same_power(u,v,a):
    """Is u**a exactly v, for positive rational u, v and a?"""
    p,q=a.numerator,a.denominator
    for x,y in [(u.numerator,v.numerator),(u.denominator,v.denominator)]:
        z=_root(x,q)
        if z is None or z!=_root(y,p):return False
    return True

def _points(w1,r1,w2,r2):
    w1,r1,w2,r2=map(Q,(w1,r1,w2,r2))
    if not (w1>0 and w2>0 and w1!=w2 and 0<r1<1 and 0<r2<1):
        raise ValueError("need distinct positive rates and ratios strictly between 0 and 1")
    return w1,r1,w2,r2

def compatible(w1,r1,w2,r2):
    """Two-point compatibility. Exact endpoints are excluded."""
    w1,r1,w2,r2=_points(w1,r1,w2,r2)
    alpha=w1/w2
    a=min(ONE,alpha*r1)
    if (r2-a)*(w2-w1)<=0:return False
    if _same_power(1-r1,1-r2,alpha):return False
    for n in [20,40,80,160,320]:
        s=sign(difference(log_bounds(1-r2,n),scaled(alpha,log_bounds(1-r1,n))))
        if s is not None:return s*(w2-w1)>0
    raise ArithmeticError("endpoint too close for the selected log enclosures")

def _K(w,r,tau,n):
    if tau==r:
        c=w*r/(1-r)
        return c,c
    return scaled(w*r/(r-tau),log_bounds((1-tau)/(1-r),n))

@dataclass(frozen=True)
class Calibration:
    tau: tuple
    hot_capacity: tuple
    conductance: tuple
    first_Fprime: tuple
    second_Fprime: tuple

def calibrate(w1,r1,w2,r2,bits=70):
    """Solve for one exchanger. No empirical tolerances or floating sign tests."""
    w1,r1,w2,r2=_points(w1,r1,w2,r2)
    if bits<1:raise ValueError("bits must be positive")
    if not compatible(w1,r1,w2,r2):raise ValueError("incompatible readings")
    F1,F2=w1*r1,w2*r2
    lo=ZERO
    top=hi=min(ONE,F1/F2)
    # Try two interior points in case one is an exact unknown root.
    for step in range(3*bits+128):
        if hi-lo<=Q(1,1<<bits) and lo>0 and hi<top:break
        ok=False
        for n in [28,56,112,224,448]:
            for f in (Q(1,2),Q(1,3)):
                t=lo+(hi-lo)*f
                s=sign(difference(_K(w1,r1,t,n),_K(w2,r2,t*F2/F1,n)))
                if s is None:continue
                if s==0:lo=hi=t
                elif s*(w2-w1)>0:lo=t
                else:hi=t
                ok=True
                break
            if ok:break
        if not ok:raise ArithmeticError("inconclusive sign; increase the log series length")
    else:raise ArithmeticError("root too close to a limiting device")
    n=max(48,(bits+2)//3+10)
    def deriv(r,k):
        l=slope_bounds((1-k*hi)/(1-r),n)[0]
        h=slope_bounds((1-k*lo)/(1-r),n)[1]
        return scaled(r*r,(l,h))
    return Calibration((lo,hi),(F1/hi,F1/lo),
                       (_K(w1,r1,lo,n)[0],_K(w1,r1,hi,n)[1]),
                       deriv(r1,ONE),deriv(r2,F2/F1))

