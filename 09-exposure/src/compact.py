"""Adaptive log-rate interpolation with a priori span bounds.

Public interface: compress_hour(x10, tol), expand_hour(byte_string, E).
One temperature block has 60 int16 readings on a 0.1 degree Celsius grid.
A result is a thermal exposure interval, not a reconstruction of the input.
See docs/packet_format.md for the stable little-endian format.
"""
from __future__ import annotations
import math
from functools import lru_cache
import numpy as np
from bounds import h, rate, centre, radius, exact_mean, E_MIN, E_MAX

NODES=((),(.9941125496954283,),(.5569219381653056,1.113843876330611),
       (.48429582589031,.86595211079188,1.15846453333376))
# Bounds rounded up, checked independently by polynomial extrema in tests.
OMEGA=(0.,.247066,.06649,.011917)
AMP=(0.,1.201,1.572,1.840)
# In each pair: number of anchors and bits per normalized coordinate.
MODES=((0,0),(1,8),(1,16),(2,8),(2,12),(2,16),(3,8),(3,10),(3,13),(3,16))
COST=np.array([3+(k*q+7)//8 for k,q in MODES],dtype='int16')
RAW,SPLIT=14,15
GUARD=2e-11

def span_bounds(m,q,R,n):
    """Safe upper bound for the harmonic centre at every 0.4 <= E <= 1.2."""
    if m==0:
        return (n-2.)/n*np.tanh(.5*E_MAX*R)+GUARD
    rem=[None,lambda x:OMEGA[1]*x*x/16,
              lambda x:OMEGA[2]*x**3/(36*np.sqrt(3.)),
              lambda x:OMEGA[3]*5*x**4/1152][m](R)
    return np.tanh(rem+AMP[m]*R/(2*(2**q-1))+GUARD)

def choose(R,n,tol):
    """Minimize bytes, break ties by smaller bound. Mode -1 means refine."""
    if not 0<tol<1:raise ValueError('Require 0 < tol < 1')
    tags=np.full(np.shape(R),-1,dtype='int8')
    best=np.full(np.shape(R),np.inf)
    cost=np.full(np.shape(R),100,dtype='int16')
    for j,(m,q) in enumerate(MODES):
        b=span_bounds(m,q,R,n)
        ok=(b<=tol)&((COST[j]<cost)|((COST[j]==cost)&(b<best)))
        tags=np.where(ok,np.int8(j),tags)
        best=np.where(ok,b,best)
        cost=np.where(ok,COST[j],cost)
    return tags,best

def lagrange_coefficients(e,m):
    # We interpolate K(E)/E after removing the offset h_min. Multiplication
    # by E imposes K(0)=0 without a stored anchor.
    z=NODES[m]
    return [e*math.prod((e-w)/(v-w) for w in z if v!=w) for v in z]

def half_cumulant_interval(m,R):
    # Coefficients after division by factorial, before multiplying by nodal polynomial.
    if m==1:return 0., R**2/8
    if m==2:return -R**3/(36*np.sqrt(3.)), R**3/(36*np.sqrt(3.))
    if m==3:return -R**4/192, R**4/288
    raise ValueError('Unsupported degree')

@lru_cache(maxsize=12)
def table(e):
    return rate(np.arange(-300,1051)/10.,e)

def codewords(z,m,q,a,R):
    if m==0:return ()
    ans=[]
    for k in NODES[m]:
        v=np.log(table(k)[z+300].mean(axis=-1))/k
        hunit=(v-a)/R
        if not (np.all(hunit>=-1e-8) and np.all(hunit<=1+1e-8)):
            raise ArithmeticError('Normalization failure')
        ans.append(np.rint(np.clip(hunit,0,1)*(2**q-1)).astype('int64'))
    return tuple(ans)

def interval(a,R,m,q,n,codes,e):
    if not E_MIN<=e<=E_MAX:raise ValueError('E must be in [0.4,1.2] eV')
    if m==0:
        lo=np.exp(e*a); hi=np.exp(e*(a+R))
        return ((n-1)*lo+hi)/n, (lo+(n-1)*hi)/n
    coef=lagrange_coefficients(e,m)
    logest=e*a+R*sum(w*v for w,v in zip(coef,codes))/(2**q-1)
    de=R*sum(abs(w) for w in coef)/(2*(2**q-1))+GUARD
    f=e*math.prod(e-v for v in NODES[m])
    p,t=half_cumulant_interval(m,R)
    return np.exp(logest-de+np.minimum(p*f,t*f)),np.exp(logest+de+np.maximum(p*f,t*f))

def header(tag,a=0,b=0):
    lo,hi=int(a)+300,int(b)+300
    pair=hi*(hi+1)//2+lo if tag<RAW else 0
    return int((int(tag)<<20)|pair).to_bytes(3,'little')

def parse_header(data):
    if len(data)!=3:raise ValueError('Incomplete header')
    word=int.from_bytes(data,'little')
    tag=word>>20
    value=word&0xFFFFF
    if tag in (RAW,SPLIT) and not value:return tag,None,None
    if tag>=len(MODES) or value>=1351*1352//2:raise ValueError('Invalid tag or extrema')
    hi=(math.isqrt(8*value+1)-1)//2
    lo=value-hi*(hi+1)//2
    return tag,lo-300,hi-300

def compress_hour(z,tol=.01):
    z=np.asarray(z)
    if (z.shape not in ((60,),(12,)) or not np.issubdtype(z.dtype,np.integer) or
            np.any(z<-300) or np.any(z>1050)):
        raise ValueError('Need 60 or 12 integer tenths in [-300,1050]. Pre-screen before encoding.')
    z=z.astype('int16')
    def node(x):
        n=len(x)
        low,high=int(x.min()),int(x.max())
        a=h(low/10); R=h(high/10)-a
        tag=int(choose(R,n,tol)[0])
        if tag>=0:
            m,q=MODES[tag]
            codes=codewords(x,m,q,a,R)
            payload=sum(int(v)<<(q*i) for i,v in enumerate(codes))
            return header(tag,low,high)+payload.to_bytes(int(COST[tag])-3,'little')
        raw=header(RAW)+x.astype('<i2').tobytes()
        if n<=15:return raw
        split=header(SPLIT)+node(x[:n//2])+node(x[n//2:])
        return raw if len(raw)<=len(split) else split
    return node(z)

def expand_hour(data,e=.7,n=60):
    if n not in (12,60):raise ValueError('n must be 12 or 60')
    if not E_MIN<=e<=E_MAX:raise ValueError('E must be in [0.4,1.2] eV')
    def node(i,n):
        tag,low,high=parse_header(data[i:i+3])
        i+=3
        if tag==SPLIT:
            if n<=15:raise ValueError('Tree depth limit')
            l1,u1,i=node(i,n//2)
            l2,u2,i=node(i,n//2)
            return (l1+l2)/2,(u1+u2)/2,i
        if tag==RAW:
            z=np.frombuffer(data,dtype='<i2',count=n,offset=i)
            if np.any(z<-300) or np.any(z>1050):raise ValueError('Invalid raw sample')
            d=exact_mean(z,10,e)
            return d,d,i+2*n
        a=h(low/10); R=h(high/10)-a
        m,q=MODES[tag]
        b=int(COST[tag])-3
        if len(data)<i+b:raise ValueError('Truncated payload')
        value=int.from_bytes(data[i:i+b],'little')
        if value>>(m*q):raise ValueError('Nonzero padding')
        codes=[(value>>(q*j))%(2**q) for j in range(m)]
        l,u=interval(a,R,m,q,n,codes,e)
        return l,u,i+b
    l,u,j=node(0,n)
    if j!=len(data):raise ValueError('Extra payload')
    return l,u

class Batch:
    """Vectorized tree on a 2-D integer matrix. Leaves know only their packet values."""
    def __init__(self,z,tol=.01):
        rows,n=z.shape
        if n not in (12,15,30,60) or not np.issubdtype(z.dtype,np.integer) or z.min()<-300 or z.max()>1050:
            raise ValueError('Expected 12,15,30,60 temperatures in deci-degrees C')
        self.n=n
        self.tol=tol
        self.rows=rows
        self.a=h(z.min(axis=1)/10.)
        self.R=h(z.max(axis=1)/10.)-self.a
        self.tag,self.cap=choose(self.R,n,tol)
        self.leaves=[]
        self.size=np.full(rows,3+2*n,dtype=np.int16)
        self.raw=np.zeros(rows,dtype=np.int16)
        self.tree=None
        for j,(m,q) in enumerate(MODES):
            ix=np.flatnonzero(self.tag==j)
            if not len(ix):continue
            words=codewords(z[ix],m,q,self.a[ix],self.R[ix])
            self.leaves.append((ix,m,q,words))
            self.size[ix]=COST[j]
        fail=np.flatnonzero(self.tag<0)
        if len(fail) and n>15:
            child=Batch(z[fail].reshape(-1,n//2),tol)
            cost=3+child.size.reshape(-1,2).sum(axis=1)
            better=cost<self.size[fail]
            ix=fail[better]
            self.tree=(child,ix,better)
            self.tag[ix]=SPLIT
            self.size[ix]=cost[better]
            self.cap[ix]=child.cap.reshape(-1,2).max(axis=1)[better]
            self.raw[ix]=child.raw.reshape(-1,2).sum(axis=1)[better]
            fail=fail[~better]
        self.raw_index=fail
        self.raw_data=z[fail]
        self.tag[fail]=RAW
        self.raw[fail]=n
        self.cap[fail]=0.
        assert np.all(self.cap<=tol) and (self.tag>=0).all()
    def query(self,e):
        l=np.zeros(self.rows);u=np.zeros(self.rows)
        for ix,m,q,words in self.leaves:
            l[ix],u[ix]=interval(self.a[ix],self.R[ix],m,q,self.n,words,e)
        if self.tree is not None:
            child,ix,ok=self.tree
            ll,uu=child.query(e)
            l[ix]=ll.reshape(-1,2).mean(axis=1)[ok]
            u[ix]=uu.reshape(-1,2).mean(axis=1)[ok]
        if len(self.raw_index):
            l[self.raw_index]=u[self.raw_index]=exact_mean(self.raw_data,10,e)
        return l,u
