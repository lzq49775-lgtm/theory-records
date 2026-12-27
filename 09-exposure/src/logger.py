"""One-minute PV logger. Power sums in a common Arrhenius coordinate.

The 12-byte payload is minimum and maximum in signed integer deci-degrees C,
a 22-bit sum and a 38-bit sum of squares packed into a little-endian uint64.
Tags for a framed stream cost one more byte. Restart at every 60-minute hour.
"""
from __future__ import annotations
import struct
from functools import lru_cache
from typing import NamedTuple
import numpy as np
from bounds import (KB,T0,h,Record,atoms,centre,radius, E_MIN,E_MAX,
                    summarize,energy_envelope,finite,exact_mean)

LAM = E_MAX/(1+2/np.sqrt(3.))
M = 65535
TAG_RECORD, TAG_SPLIT, TAG_RAW=0,1,2
SAFETY = 2e-11  # engineering guard on log-ratio, no claim of interval arithmetic
FMT=struct.Struct('<hhQ')

def qmin(min10,max10,lam=LAM):
    return np.rint(M*np.exp(lam*(h(min10/10.)-h(max10/10.)))).astype(np.int64)

@lru_cache(maxsize=1)
def code_table(lam=LAM):
    g=h(np.arange(-300,1051)/10.)
    y=np.exp(lam*np.minimum(0.,g[None,:]-g[:,None]))
    return np.rint(M*y).astype(np.uint16)

class Packet(NamedTuple):
    n: int
    a: np.ndarray
    b: np.ndarray
    s: np.ndarray
    ss: np.ndarray
    lam: float=LAM

def encode(x,lam=LAM):
    x=np.asarray(x)
    n=x.shape[-1]
    if not np.issubdtype(x.dtype,np.integer) or n<2 or n>60 or np.min(x)<-300 or np.max(x)>1050:
        raise ValueError('Require n=2..60 integer temperatures in [-300,1050] tenths of a degree C.')
    if lam<=0: raise ValueError('The transform energy must be positive')
    a=x.min(axis=-1).astype(np.int64)
    b=x.max(axis=-1).astype(np.int64)
    v=code_table(lam)[b[...,None]+300,x+300]
    if v.min()==0:
        raise ValueError('Coordinate underflow: use a smaller transform energy or a shorter block')
    return Packet(n,a,b,v.sum(axis=-1,dtype=np.int64),
                  np.einsum('...i,...i->...',v,v,dtype=np.int64),lam)

def pack(p):
    if p.lam!=LAM:
        raise ValueError('Only the fixed default energy is supported in this format')
    if int(p.s)>=1<<22 or int(p.ss)>=1<<38:
        raise OverflowError('Packet exceeds bit allocation')
    return FMT.pack(int(p.a),int(p.b),int(p.s)+(int(p.ss)<<22))

def unpack(data,n):
    a,b,z=FMT.unpack(data)
    return Packet(n,np.int64(a),np.int64(b),np.int64(z%2**22),np.int64(z>>22))

def _log_spectrum(p:Packet):
    """Return a pair of exponential sums with E-independent supports.
    Offset h(Tmax) is separated to avoid cancellation in their ratio."""
    n,a,b,s,ss,lam=p
    q0=qmin(a,b,lam)
    if np.any(q0<1):
        raise ValueError('Unsupported range')
    rec=Record(n,q0,np.full_like(q0,M),s,ss,1.)
    pair=atoms(rec)
    # Extremal tuples depend on the moments only. Their order flips at lam and 2*lam.
    logs=[tuple((w,np.log(x/M)/lam) for w,x in zip(v.count,v.t)) for v in pair]
    span=np.log(M/q0)/lam
    min_y=np.exp(lam*(h(a/10.)-h(b/10.)))
    eta=-np.log1p(-.5/(M*min_y))/lam
    return logs,span,eta

def _spec(logs,e,n):
    return [sum(w*np.exp(e*v) for w,v in samp)/n for samp in logs]

def reconstruct(p:Packet,e=.7):
    """Average rate interval including conservative fixed-point quantization error."""
    if np.min(e)<E_MIN-1e-12 or np.max(e)>E_MAX+1e-12:
        raise ValueError('energy outside validated range')
    logs,span,eta=_log_spectrum(p)
    d0,d1=_spec(logs,e,p.n)
    c=e*h(p.b/10.)
    return (np.minimum(d0,d1)*np.exp(c-e*eta-SAFETY/2),
            np.maximum(d0,d1)*np.exp(c+e*eta+SAFETY/2))

def certificate(p:Packet,step=.05,return_grid=False):
    """Bound max absolute relative error on the entire closed energy interval.
    The log-ratio remainder follows from the tilted-variance identity.
    """
    steps=int(round((E_MAX-E_MIN)/step))
    if steps<1 or abs(steps*step-(E_MAX-E_MIN))>1e-10:
        raise ValueError('step must partition the interval exactly')
    logs,span,eta=_log_spectrum(p)
    d=np.zeros_like(span,dtype=float)
    for e in np.linspace(E_MIN,E_MAX,steps+1):
        x,y=_spec(logs,e,p.n)
        d=np.maximum(d,np.abs(np.log(y/x))+2*e*eta)
    d+=SAFETY
    cap=np.tanh(.5*(d+(step*span)**2/32))
    if return_grid:
        return cap,np.tanh(.5*d)
    return cap

def encode_hour(x, tolerance=.01):
    """Scalar reference encoder. Exact raw fallback ensures a hard cap.
    Splits at 60 and 30 min only. Uses a one-byte tag for every node.
    """
    x=np.asarray(x)
    if x.shape!=(60,): raise ValueError('one complete hour expected')
    def node(t):
        p=encode(t)
        if certificate(p)<=tolerance:
            return bytes([TAG_RECORD])+pack(p)
        raw=bytes([TAG_RAW])+t.astype('<i2').tobytes()
        if len(t)==15:
            return raw
        y,z=np.split(t,2)
        children=bytes([TAG_SPLIT])+node(y)+node(z)
        return children if len(children)<len(raw) else raw
    if not 0<tolerance<1: raise ValueError('tolerance must be between zero and one')
    return node(x)

def decode_hour(stream,e=.7):
    """Recover rate bounds from the bytes of a single complete hour."""
    if not E_MIN<=e<=E_MAX:
        raise ValueError('energy outside validated range')
    def read(i,n):
        tag=stream[i]; i+=1
        if tag==TAG_RECORD:
            p=unpack(stream[i:i+12],n)
            return (*reconstruct(p,e),i+12)
        if tag==TAG_RAW:
            x=np.frombuffer(stream,dtype='<i2',count=n,offset=i)
            v=exact_mean(x,10,e)
            return v,v,i+2*n
        if tag!=TAG_SPLIT or n<=15:
            raise ValueError('invalid node')
        a,b,i=read(i,n//2); c,d,i=read(i,n//2)
        return (a+c)/2,(b+d)/2,i
    lo,hi,i=read(0,60)
    if i!=len(stream): raise ValueError('trailing bytes')
    return lo,hi

def adaptive(x, tol=.01, step=.05, kind='rate', e=.7):
    """Vectorized code-length accounting with rate bounds at a query energy.
    The refine decision uses the full E interval, never that specific query.
    """
    n=x.shape[-1]
    if n not in (60,30,15) or kind not in ('rate','temperature'):
        raise ValueError('use the 60/30/15 tree and a valid coordinate')
    if kind=='rate':
        p=encode(x)
        cap=certificate(p,step=step)
        lo,hi=reconstruct(p,e)
    else:
        rec=summarize(x,10)
        cap=energy_envelope(rec,step=step)+SAFETY
        lo,hi=finite(rec,e)
    size=np.full(len(x),13,dtype=np.int16)
    # Frequency of raw leaves and splits is separate from any fallback decision.
    rawmins=np.zeros_like(size)
    splits=np.zeros_like(size)
    fail=cap>tol
    if np.any(fail):
        f=x[fail]
        cost=1+2*n
        exact=exact_mean(f,10,e)
        if n>15:
            s,a,b,r,c,k=adaptive(f.reshape(-1,n//2),tol,step,kind,e)
            child=1+s.reshape(-1,2).sum(axis=1)
            use=child<cost
            size[fail]=np.minimum(cost,child)
            lo[fail]=np.where(use,a.reshape(-1,2).mean(axis=1),exact)
            hi[fail]=np.where(use,b.reshape(-1,2).mean(axis=1),exact)
            rawmins[fail]=np.where(use,r.reshape(-1,2).sum(axis=1),n)
            splits[fail]=np.where(use,1+c.reshape(-1,2).sum(axis=1),0)
            cap[fail]=np.where(use,k.reshape(-1,2).max(axis=1),0)
        else:
            size[fail]=cost
            lo[fail]=hi[fail]=exact
            rawmins[fail]=n
            cap[fail]=0
    return size,lo,hi,rawmins,splits,cap
