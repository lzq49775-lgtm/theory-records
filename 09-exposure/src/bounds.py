"""Arrhenius-rate envelopes for logger records.

Temperatures entering summarize() are in fixed-point units: pass scale=10 for
integer tenths of a degree Celsius, scale=1 for Celsius. Returned supports and
ordinary moments are in degrees Celsius. For at most 1,440 values in
[-300,1050], products and intermediate squares fit into int64.
"""
from __future__ import annotations
from typing import NamedTuple
import numpy as np

KB = 8.617333262145e-5   # eV/K
T0 = 298.15
E_MIN, E_MAX = 0.4, 1.2

def h(t):
    """Reciprocal-temperature coordinate, in 1/eV."""
    return (1/T0-1/(np.asarray(t)+273.15))/KB

def rate(t, e=0.7):
    return np.exp(e*h(t))

class Record(NamedTuple):
    n: int
    low: np.ndarray
    high: np.ndarray
    s: np.ndarray
    ss: np.ndarray
    scale: float = 1.
    def moments(self):
        v = np.maximum(0.,self.n*self.ss-self.s*self.s)
        return self.s/(self.n*self.scale), v/(self.n*self.scale)**2
    def bounds(self):
        return self.low/self.scale,self.high/self.scale

def summarize(x, scale=1.):
    x=np.asarray(x)
    if x.ndim==0 or x.shape[-1]<2 or scale<=0:
        raise ValueError('Need at least two observations and a positive scale')
    dt=np.int64 if np.issubdtype(x.dtype,np.integer) else np.float64
    if x.shape[-1]>1440 or np.min(x)<-30*scale or np.max(x)>105*scale or scale>10 or not np.isfinite(x).all():
        raise ValueError('Require finite PV data in [-30,105] deg C, n <= 1440, scale <= 10')
    s=x.sum(axis=-1,dtype=dt)
    ss=np.einsum('...i,...i->...',x,x,dtype=dt)
    return Record(x.shape[-1],x.min(axis=-1).astype(dt),x.max(axis=-1).astype(dt),s,ss,float(scale))

class Atoms(NamedTuple):
    t: tuple
    count: tuple
    n: int
    def integrate(self,e):
        if np.min(e)<E_MIN-1e-12 or np.max(e)>E_MAX+1e-12:
            raise ValueError('The audited E interval is 0.4 to 1.2 eV')
        return sum(w*rate(x,e) for w,x in zip(self.count,self.t))/self.n

def _quad(rec:Record,upper:bool)->Atoms:
    """Reserve one observed minimum and maximum, then maximize (+) or
    minimize (-) with extremal multiplicities on the remaining m points."""
    n,a,b,s,q,scale=rec
    if n==2:
        return Atoms((a/scale,b/scale),(1,1),2)
    m=n-2
    p,other,sign=(b,a,1) if upper else (a,b,-1)
    # u and u2 are first and second power sums about the pivot.
    u=s-a-b-m*p
    u2=q-a*a-b*b-2*p*(s-a-b)+m*p*p
    numer=m*u2-u*u
    if np.issubdtype(np.asarray(u2).dtype,np.integer):
        k=np.floor_divide(numer,np.maximum(u2,1))
        assert np.all(numer>=0)
    else:
        k=np.floor(np.divide(numer,u2,out=np.zeros_like(u2),where=u2>0))
        k=np.clip(k,0,m-1)
    r=m-k
    assert np.all(r>=1)
    rad=np.maximum(r*u2-u*u,0.)
    c=p+u/r
    reg=c-sign*np.sqrt(rad/np.maximum(r-1,1))/r
    rem=c+sign*np.sqrt(rad*(r-1))/r
    return Atoms((other/scale,p/scale,reg/scale,rem/scale),(1,1+k,r-1,1),n)

def atoms(rec):
    return _quad(rec,False),_quad(rec,True)

def finite(rec,e=0.7):
    lo,hi=atoms(rec)
    return lo.integrate(e),hi.integrate(e)

def ordinary(rec,e=0.7):
    """Arbitrary probability weights on the same [a,b]."""
    mu,v=rec.moments()
    a,b=rec.bounds()
    def val(p):
        d=p-mu
        w=v/np.where(v+d*d>0,v+d*d,1.)
        x=mu-v/np.where(d!=0,d,1.)
        return w*rate(p,e)+(1.-w)*rate(x,e)
    return val(a),val(b)

def taylor(rec,e=0.7):
    mu,v=rec.moments()
    z=mu+273.15
    b=e/KB
    return rate(mu,e)*(1.+.5*v*b*(b-2*z)/z**4)

def centre(lo,hi):
    """Harmonic centre: minimax for absolute relative error."""
    return 2*lo*hi/(lo+hi)

def radius(lo,hi):
    return np.maximum(0.,(hi-lo)/(lo+hi))

def energy_envelope(rec, step=.1, *, discrete=False):
    """Conservative relative error bound over [0.4,1.2] eV.
    The discrete option omits the remainder and applies to grid points only.
    """
    steps=int(round((E_MAX-E_MIN)/step))
    if steps<1 or abs(steps*step-(E_MAX-E_MIN))>1e-10:
        raise ValueError('step must partition the interval exactly')
    a,b=rec.bounds()
    slack=0 if discrete else (step*(h(b)-h(a)))**2/32
    l,u=atoms(rec)
    d=np.zeros_like(a,dtype=float)
    for e in np.linspace(E_MIN,E_MAX,steps+1):
        d=np.maximum(d,np.log(u.integrate(e)/l.integrate(e)))
    return np.tanh(.5*(d+slack))

def exact_mean(x,scale=1.,e=.7):
    """Direct reference from all samples before summarization."""
    return np.mean(rate(np.asarray(x)/scale,e), axis=-1)
