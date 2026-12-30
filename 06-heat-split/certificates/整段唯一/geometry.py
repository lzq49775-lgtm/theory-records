"""Certified one-device derivative estimates on a closed price band.
No root finding in this file. All comparisons use rational enclosures.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"双端结构"))
from jets import I,raw,region,span,G,cut,mid,size,width,N,Nvals,L,exp,b,U,A,pU,r,inverse

H=region('8.5','11.5')
V=region('.0883','.1535')
R=U-r
KU=A/R
def lower(q): return raw(q.l)
def upper(q): return raw(q.u)
def inside(q,l,u): return q.l>l.u and q.u<u.l
def apart(a,b): return a.l>b.u or a.u<b.l
def restrict(x,y):
    return raw(max(x.l,y.l),min(x.u,y.u))
def hull(a,b): return raw(min(a.l,b.l),max(a.u,b.u))

@lru_cache(maxsize=29000)
def at_a(lo,hi):
    a=raw(lo,hi)
    n,np,npp=Nvals(a,2)
    h=a+99*L(a)
    hp=1+99*(1+np)
    return h,n,np/hp,100*npp/(hp*hp*hp)

@lru_cache(maxsize=36000)
def at_t(lo,hi):
    t=raw(lo,hi)
    u,up,e,ep=Nvals(t,3)
    return u,-up,e,ep,L(t)

def base(a,t,band=V):
    h,n,nh,nhh=at_a(a.l,a.u)
    if h.u<0 or h.u<=t.l or a.l>=t.u:return None
    u,d,e,ep,l=at_t(t.l,t.u)
    D=h+u
    if D.l<=0:return ()
    s=(h-t)/D
    if s.l>=r.u or s.u<0:return None
    s=restrict(s,raw(0,r.u))
    v=s*s*d
    if apart(v,band):return None
    v=restrict(v,band)
    B=2*d*(1-s*d)+(h-t)*e
    Y=n+t
    # sign of derivative of S at fixed v, multiplied by B Y^2 / [s(1-s)]
    sign=e*(n-u)*Y+2*d*(d*Y-(n-u))+D*nh*B
    return h,n,nh,nhh,u,d,e,ep,l,D,s,v,B,Y,sign

def metrics(t,vals):
    h,n,nh,nhh,u,d,e,ep,l,D,s,v,B,Y,sign=vals
    th=2*d*(1-s)/B
    sh=s*e*th/(2*d)
    Bh=-2*e*th*(1-2*s*d)-2*d*d*sh+(1-th)*e+(h-t)*ep*th
    thh=th*(-e*th/d-sh/(1-s)-Bh/B)
    shh=sh*((3*e/(2*d)+ep/e)*th)+s*e*thh/(2*d)
    Yh=nh+th
    F=1-l/Y
    Fh=(l/Y*Yh-(1-d)*th)/Y
    Fhh=(l/Y*(nhh+thh)-2*Fh*Yh-e*th*th-(1-d)*thh)/Y
    Sh=sh*F+s*Fh
    Shh=shh*F+2*sh*Fh+s*Fhh
    S=s*F
    J=1/(S-v)
    Jh=-Sh*J*J
    Jhh=(2*Sh*Sh*J-Shh)*J*J
    # q = -d/dv log(x_h(v)-r). Subscript t is the partial at fixed h.
    q=(h+n)/(Y*s*s*B)
    st=(s*d-1)/D
    Bt=-2*e*(1-2*s*d)-2*d*d*st-e+(h-t)*ep
    qt=q*(-1/Y-2*st/s-Bt/B)
    qh=q*((1+nh)/(h+n)-Yh/Y-2*sh/s-Bh/B)
    Jhv=Jh*(2*J-q)-J*qh
    return J,Jh,Jhh,Jhv,q,qh,qt

def split(a,t,depth,hscale):
    if hscale*width(a)>width(t):
        return [(c,t,depth+1) for c in cut(a)]
    return [(a,c,depth+1) for c in cut(t)]

def exterior():
    # For relevant recipients we only need -ln(100)<alpha<1.
    assert b.u<I('4.61').l and r.u<(exp(I(1))*KU).l
    assert (r*r*(-Nvals(I(4))[1])).u<V.l
    assert pU.u<V.u and exp(I('.70')).l>2*G
    stack=[(region('-4.61',1),region('-.70',4),0)]
    count=Counter()
    depth=0
    while stack:
        a,t,k=stack.pop()
        depth=max(k,depth)
        h=at_a(a.l,a.u)[0]
        if h.l>H.l and h.u<H.u:
            count['central']+=1
            continue
        vals=base(a,t)
        if vals is None:
            count['excluded']+=1
            continue
        if vals:
            sign=vals[-1]
            if h.u<H.u and sign.l>0:
                count['increasing']+=1
                continue
            if h.l>H.l and sign.u<0:
                count['decreasing']+=1
                continue
        assert k<50,(a.fmt(),t.fmt(),h.fmt(),vals[-1].fmt() if vals else '-')
        stack.extend(split(a,t,k,5))
    print('Exterior rectangles:',sum(count.values()),'max depth',depth,dict(count),flush=True)

# Conservative constants for a separate verification in prices.py.
# The t-derivative of q is positive; hence q decreases with the price.
Jband=region('3.13','3.25')
Jpband=region('3.13','3.195')
JhhFloor=I('.0041')
Jhvband=region('.18','.50')
qband=region('2.75','4.46')
qhband=region('-.18','-.03')

def qlo(v):
    return I('5.35')-18*v

def qhi(v):
    return I('6.45')-22*v

def jhi(v):
    return upper(Jpband)+raw(max(0,I('.12').l-v.u),max(0,I('.12').u-v.l))*I('1.8')

def enclosed(q,bnd):
    return q.l>bnd.l and q.u<bnd.u

def central():
    count=Counter()
    abox=region('-3.4','-3.0')
    tbox=region('1.5','2.6')
    assert at_a(abox.l,abox.l)[0].u<H.l and at_a(abox.u,abox.u)[0].l>H.u
    def price_at(h,t):
        u,d=N(t,True)
        s=(h-t)/(h+u)
        return -d*s*s
    assert price_at(lower(H),lower(tbox)).l>V.u and price_at(upper(H),upper(tbox)).u<V.l
    # For h fixed, v increases in s. At a fixed t, it increases with h.
    stack=[(abox,tbox,0)]
    depth=0
    while stack:
        a,t,k=stack.pop()
        depth=max(depth,k)
        h=at_a(a.l,a.u)[0]
        vals=base(a,t)
        if apart(h,H) or vals is None:
            count['outside']+=1
            continue
        if vals and 10*width(a)<G and width(t)<G//20:
            s,v=vals[10:12]
            J,Jh,Jhh,Jhv,q,qh,qt=metrics(t,vals)
            if (s.l>G//2 and s.u<r.l and enclosed(J,Jband)
                and J.u<jhi(v).l and q.u<qhi(v).l and q.l>qlo(v).u
                and (v.u<I('.12').l or enclosed(J,Jpband))
                and Jhh.l>JhhFloor.u and enclosed(Jhv,Jhvband)
                and enclosed(q,qband) and enclosed(qh,qhband) and qt.l>0):
                count['core']+=1
                continue
        assert k<42,(a.fmt(),t.fmt(),h.fmt(),[x.fmt(9) for x in metrics(t,vals)])
        stack.extend(split(a,t,k,3))
    print('Central rectangles:',sum(count.values()),'max depth',depth,dict(count),flush=True)
    print('J in',Jband.fmt(3),'and',Jpband.fmt(3),'for v >= .12.')
    print('J_hh >',JhhFloor.fmt(4),'J_hv in',Jhvband.fmt(2))
    print('5.35-18v < q < 6.45-22v; J < 3.195 + 1.8 max(0,.12-v).')
    print('q in',qband.fmt(2),'q_h in',qhband.fmt(2),'q_t > 0, 1 < x < cap.')

if __name__=='__main__':
    exterior()
    central()
    print('PASS. Type localization, strict h-convexity, mixed derivative and elasticity bounds.')
