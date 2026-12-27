"""Shared interval computations. Use the earlier rational arithmetic without edits."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'联合边界复核'))
from rational import I, raw, region, S, b, r, m, U, A, pU, RU, g, kernel, exp, bisect
from lower import K, C, delta_upper, split

a=1-r
R=U-r
P=region('.135','.1365')
H=region('8.8','9.9')
V=region('.127','.137')
# Q encloses the trial scalar q/a denoted by y in the proof; K=g/a.
Q=K*region('.99950576138942273','.99950576138942274')
P0=I('.13573880939194551')
XI0=I('3.27921517014545764')
C1=I('.317505')


def inside(x, box):
    return x.l>box.l and x.u<box.u


def mid(x):
    return raw((x.l+x.u)//2)


def hj(xi):
    return 99*kernel(-xi)[0]-xi


def lpp(t):
    e=exp(-t)
    return e*((t-2)+(t+2)*e)/((1-e)*(1-e)*(1-e))


def point(t,xi):
    l,lp=kernel(t)
    y,yp=kernel(xi)
    h=hj(xi)
    n=h+l-t
    s=1-l/n
    d=1-lp
    v=s*s*d
    Y=y+t
    F=1-l/Y
    return h,s,v,s*F


def geometry(t,xi):
    """j and its h, hh, v derivatives. h derivatives keep the price v fixed."""
    l,lp=kernel(t)
    y,yp=kernel(xi)
    h,s,v,score=point(t,xi)
    n=h+l-t
    d=1-lp
    e=exp(-t)
    u=1-e
    dp=-lpp(t)
    dpp=-dp-e*(1-e*(t+1))/(u*u*u)-3*dp*e/u
    # Partial derivatives with respect to independent t and h.
    sh=l/(n*n)
    st=(s*d-1)/n
    shh=-2*sh/n
    sht=(lp+2*(1-s)*d)/(n*n)
    stt=(dp*s+2*d*st)/n
    vh=2*s*sh*d
    vt=2*s*st*d+s*s*dp
    vhh=2*d*(sh*sh+s*shh)
    vht=2*d*(sh*st+s*sht)+2*s*sh*dp
    vtt=2*d*(st*st+s*stt)+4*s*st*dp+s*s*dpp
    assert vt.u<0
    # Implicit t(h,v) and xi(h), then total derivatives at fixed v.
    th=-vh/vt
    thh=-(vhh+2*vht*th+vtt*th*th)/vt
    xih=-1/(1+99*(1-yp))
    xihh=-99*lpp(xi)*xih*xih*xih
    Y=y+t
    Yh=yp*xih+th
    Yhh=lpp(xi)*xih*xih+yp*xihh+thh
    F=1-l/Y
    Ft=(l/Y-lp)/Y
    Fh=(l/Y*Yh-lp*th)/Y
    Fhh=(l/Y*Yhh-2*Fh*Yh+dp*th*th-lp*thh)/Y
    # Total h-derivatives of s; score=s*F.
    Sh=sh+st*th
    Shh=shh+2*sht*th+stt*th*th+st*thh
    slopeh=Sh*F+s*Fh
    slopehh=Shh*F+2*Sh*Fh+s*Fhh
    slopet=st*F+s*Ft
    j=1/(score-v)
    jh=-slopeh*j*j
    jhh=(2*slopeh*slopeh*j-slopehh)*j*j
    jv=(1-slopet/vt)*j*j
    return j,jh,jhh,jv
