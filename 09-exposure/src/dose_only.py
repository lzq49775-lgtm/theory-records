"""Fixed 1% exposure-only profile. It trades exact temperature extrema for bytes.

Every block begins with two selector bits and either 2, 3 or 4 total bytes
or an escape 0x03 followed by one extrema-preserving packet. Use only with
temperatures already on the exact 0.1 degree C input grid.
"""
from __future__ import annotations
import math
import numpy as np
from compact import (NODES,OMEGA,AMP,GUARD,RAW,SPLIT,COST,parse_header,table,
    lagrange_coefficients,half_cumulant_interval,compress_hour,expand_hour,h,centre)
from bounds import E_MIN,E_MAX
H0=float(h(-30.))
WIDTH=float(h(105.))-H0
LIMITS=(0.,.69,1.85,3.07)
def cap(m,s):
    lo,hi=half_cumulant_interval(m,s)
    return np.tanh(OMEGA[m]*(hi-lo)/2+1.2*WIDTH/8190+
            AMP[m]*(NODES[m][-1]-NODES[m][0])*s*s/(16*255)+GUARD)

def form(z,m,r):
    # z has integer tenths over the last axis. Scalar and batch paths coincide.
    u=np.searchsorted(LIMITS[m]*np.arange(1,5)/4,r)
    if not np.all(u<4):raise ArithmeticError('Span threshold failed')
    s=(u+1)*LIMITS[m]/4
    x=NODES[m]
    phi=[np.log(table(e)[z+300].mean(axis=-1))/e for e in x]
    q=np.rint(4095*(phi[0]-H0)/WIDTH).astype('int64')
    if not np.all((q>=0)&(q<=4095)):raise ArithmeticError('Global code out of range')
    word=(m-1)+(u<<2)+(q<<4)
    for j in range(1,m):
        delta=(x[j]-x[0])*s*s/8
        v=(phi[j]-phi[0])/delta
        if not np.all((v>=-1e-9)&(v<=1+1e-9)):raise ArithmeticError('Increment out of range')
        word=word+(np.rint(255*np.clip(v,0,1)).astype('int64')<<(8+8*j))
    return word

def from_word(word,m,e):
    if not E_MIN<=e<=E_MAX:raise ValueError('Activation energy outside the supported interval')
    s=(((word>>2)&3)+1)*LIMITS[m]/4
    est=e*(H0+((word>>4)&4095)*WIDTH/4095)
    noise=e*WIDTH/8190+GUARD
    co=lagrange_coefficients(e,m)
    x=NODES[m]
    for j in range(1,m):
        delta=(x[j]-x[0])*s*s/8
        est=est+co[j]*delta*((word>>(8+8*j))&255)/255
        noise=noise+abs(co[j])*delta/510
    a,b=half_cumulant_interval(m,s)
    w=e*math.prod(e-t for t in x)
    return np.exp(est-noise+np.minimum(a*w,b*w)),np.exp(est+noise+np.maximum(a*w,b*w))

def encode_dose(z):
    z=np.asarray(z)
    if z.shape not in ((60,),(12,)) or not np.issubdtype(z.dtype,np.integer) or z.min()<-300 or z.max()>1050:
        raise ValueError('Require 12 or 60 valid integer tenths of a degree C')
    z=z.astype('int16')
    r=h(float(z.max())/10)-h(float(z.min())/10)
    for m in (1,2,3):
        if r<=LIMITS[m]:
            return int(form(z,m,r)).to_bytes(m+1,'little')
    return b'\x03'+compress_hour(z,.01)

def decode_dose(data,e=.7,n=60):
    if not data or n not in (60,12):raise ValueError('Empty block or invalid count')
    m=1+(data[0]&3)
    if m==4:
        if data[0]!=3:raise ValueError('Reserved escape')
        return expand_hour(data[1:],e,n)
    if len(data)!=m+1:raise ValueError('Incorrect length')
    return from_word(int.from_bytes(data,'little'),m,e)

def packet_end(data,i=0,n=60,dose=True):
    """First position after a packet, including any splits."""
    if i>=len(data) or i<0:raise ValueError('Unexpected end of stream')
    if dose:
        m=1+(data[i]&3)
        if m==4:
            if data[i]!=3:raise ValueError('Reserved escape')
            return packet_end(data,i+1,n,False)
        end=i+1+m
    else:
        t,_,_=parse_header(data[i:i+3])
        if t==SPLIT:
            if n<=15:raise ValueError('Invalid split')
            return packet_end(data,packet_end(data,i+3,n//2,False),n//2,False)
        end=i+(3+2*n if t==RAW else int(COST[t]))
    if end>len(data):raise ValueError('Truncated stream')
    return end

class Stream:
    """Parse real bytes, batch the regular records and decode escape packets."""
    def __init__(self,data,n=60):
        if n not in (60,12) or not data:raise ValueError('Invalid stream')
        pos=[0]
        while pos[-1]<len(data):pos.append(packet_end(data,pos[-1],n))
        self.size=np.diff(pos)
        self.pos=np.array(pos[:-1],dtype=np.int64)
        self.n=n
        v=np.frombuffer(data,dtype=np.uint8)
        self.kind=(v[self.pos]&3)+1
        self.groups=[]
        for m in [1,2,3]:
            ix=np.flatnonzero(self.kind==m)
            if len(ix):
                words=sum(v[self.pos[ix]+j].astype('int64')<<(j*8) for j in range(m+1))
                self.groups.append((ix,m,words))
        self.esc=np.flatnonzero(self.kind==4)
        self.exceptions=[data[pos[i]+1:pos[i+1]] for i in self.esc]
    def query(self,e):
        if not E_MIN<=e<=E_MAX:raise ValueError('Activation energy outside the supported interval')
        l=np.zeros(len(self.size));u=l.copy()
        for ids,m,w in self.groups:
            l[ids],u[ids]=from_word(w,m,e)
        if self.exceptions:
            l[self.esc],u[self.esc]=np.array([expand_hour(p,e,self.n) for p in self.exceptions]).T
        return l,u

def pack_all(z):
    if z.ndim!=2 or z.shape[1] not in (12,60) or not np.issubdtype(z.dtype,np.integer) or z.min()<-300 or z.max()>1050:
        raise ValueError('Require valid matrix of tenths')
    z=z.astype('int16',copy=False)
    r=h(z.max(axis=1)/10.)-h(z.min(axis=1)/10.)
    kind=1+np.searchsorted(LIMITS[1:],r)
    size=kind+1
    esc=np.flatnonzero(kind==4)
    ex=[b'\x03'+compress_hour(z[i],.01) for i in esc]
    size[esc]=[len(p) for p in ex]
    offsets=np.cumsum(size,dtype='int64')-size
    v=np.zeros(size.sum(),dtype=np.uint8)
    for m in (1,2,3):
        ids=np.flatnonzero(kind==m)
        if len(ids):
            words=form(z[ids],m,r[ids])
            for j in range(m+1):v[offsets[ids]+j]=(words>>(j*8))&255
    for i,p in zip(esc,ex):
        v[offsets[i]:offsets[i]+size[i]]=np.frombuffer(p,dtype=np.uint8)
    return v.tobytes()
