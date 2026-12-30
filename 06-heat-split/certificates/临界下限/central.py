"""Critical point isolation and analytic transversality, standard library."""
from pathlib import Path
from functools import lru_cache
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"转折复核"))
from bounds import A,I,pt,num,exp,kernel,sym,seg,G,price,invert,increasing_root,rel

r = num(".99")
b = increasing_root(4,5,lambda t:exp(t)-100)
c0 = (num("-2.67258066098732681094037794237673319171210014723191104308470495895387259"),
      num("3.26386673301107058071109862650971705324062768784707374951471279935278330"))
c1 = (num("-2.74391037080736108431632361565608925174893326275196174276371292846056005"),
      num("3.40602400112286229026903730495896618065655060142021122872065211924667297"))
v0 = num(".3984108869783308013081781620818332395706590662804002896553501979239172")
m0 = num(".34999085281553235653787122207260714607983551455296796403899973120997035")
M = seg(".3499908523",".3499908533")
V = seg(".3984108855",".3984108885")
rad = num(".00050")
mu = num(".03")


@lru_cache(maxsize=128)
def log_at(n):
    return increasing_root(".4",".45",lambda t:(1-pt(n))*exp(t)-1,261)


def thermal(m):
    v = m.c if isinstance(m,A) else m
    d = seg(log_at(v.l),log_at(v.h))
    if isinstance(m,A):
        a = 1/(1-v)
        d = m.compose(d,a,a*a)
    return b/d


def secant(d):return 1-b*exp(-d)/(b-r*d)
def H(d):return b*exp(-d)-r*(1-price(d))


def cap_coord(h,m):
    a = (1-m.c)*h.c
    q = seg(10,12)
    assert (a-m.c*kernel(pt(q.l))).l>q.l and (a-m.c*kernel(pt(q.h))).h<q.h
    for _ in range(25):
        z = a-m.c*kernel(q)
        q = I(max(q.l,z.l),min(q.h,z.h))
    Fq = 1+m.c*kernel(q,True)[1]
    assert Fq.l>0
    f = q+m*kernel(q)-(1-m)*h
    q1 = tuple(-x/Fq for x in f.d)
    w = A(q,q1,(num(0),)*len(f.Q))
    f = w+m*kernel(w)-(1-m)*h
    return A(q,q1,tuple(-x/Fq for x in f.Q))


def gap(e,t,m,v,cap,details=False):
    e,t,m,v = (A.axis(x,i,n=4,second=True) for i,x in enumerate((e,t,m,v)))
    U = thermal(m)
    budget = m*U-r
    K = secant(v)
    D = budget*v/(b-r*v)
    lam = budget/H(v)
    h = e+99*kernel(-e)
    n = kernel(e)
    u,q = kernel(t,True)
    B = n+t
    s = (h-t)/(h+u)
    S = s*(n-u)/B
    p = -q*s*s
    if cap:
        ty = cap_coord(h,m)
        excess = (lam-1)*S-lam*price(v)
    else:
        d = invert(p,True)
        j = v-d
        J = b*exp(-v)*rel(j)-r*(1-K)
        slope = budget*b/((b-r*v)*J)
        excess = (slope-1)*(S-K)-(K-D)
        V0 = B*(S-K)*(b-U*d)/(h+n)
        ty = t+(h-t)*V0/(j*J+V0)
    z = kernel(ty)
    out = u-z-(h+z)*B/(s*(h+n))*excess
    if details:
        return out,tuple(x.c for x in (U,K,D,lam,h,s,S,p,ty,z))
    return out


def shifted(center,radius):
    return tuple(x+sym(radius.h) for x in center)


def norm(j):return pt(sum(x.scale() for x in j.d[:2]))



def boxcheck(c,cap,n):
    radius = num(".0025") if cap else rad
    e,t=shifted(c,radius)
    whole,(U,K,D,lam,h,s,S,p,q,z)=gap(e,t,M,V,cap,True)
    assert h.l>0 and e.h<t.l and M.h<s.l<s.h<r.l and p.l>0
    assert lam.l>G and V.h<(b/U).l and D.h<K.l
    theta=lam*price(V)/(lam-1)
    assert theta.h<S.l
    if not cap:
        assert p.h<price(V).l and q.h<h.l and ((h-q)/(h+z)).l>M.h

    dmin=xmin=G
    # Equal grid by integer subdivision, endpoints shared.
    def parts(q):
        cuts=[q.l+q.width()*i//n for i in range(n+1)]
        return [I(u,w) for u,w in zip(cuts,cuts[1:])]
    for u in parts(e):
        for w in parts(t):
            a=gap(u,w,M,V,cap)
            x,y,z=a.hess()[:3]
            det=(x-mu)*(z-mu)-y*y
            dmin=min(det.l,dmin)
            xmin=min((x-mu).l,xmin)
    assert dmin>0 and xmin>0
    err=norm(gap(*c,M,V,cap))/mu
    assert 2*err.h<radius.l and err.h<num(".00001").l
    derivs=gap(*shifted(c,num(".00001")),M,V,cap).d[2:]
    print("cap" if cap else "all flow", "cells",n*n,"shifted H11,det lower",
          pt(xmin).show(8),pt(dmin).show(8),"central displacement bound",err.show(10))
    print("partial m, partial v",*(z.show(8) for z in derivs))
    return derivs


def minimum(m,v,cap):
    g=gap(*(c0 if cap else c1),m,v,cap)
    return I((g.c-norm(g)*norm(g)/(2*mu)).l,g.c.h)


def check():
    a,b0=boxcheck(c0,True,1)
    c,d=boxcheck(c1,False,20)
    assert a.l>0 and b0.h<0 and c.l>0 and d.h<0
    vprime=-a/b0
    along=c+d*vprime
    print("v'(m), derivative of second minimum on first zero set",
          vprime.show(9),along.show(9))
    assert along.h<num("-.4").l
    # Roots of BOTH scalar equations exist for every m throughout M.
    for cap in (True,False):
        lo=minimum(pt(M.l),pt(V.l),cap)
        hi=minimum(pt(M.h),pt(V.h),cap)
        print("left and right corner values x 1e9",(lo*10**9).show(8),(hi*10**9).show(8))
        assert lo.l>0>hi.h
    rV=num("1e-65")
    assert minimum(m0,v0-rV,True).l>0>minimum(m0,v0+rV,True).h
    vc=v0+sym(rV.h)
    y=minimum(m0,vc,False)
    print("second minimum at proposal x 1e65",(y*10**65).show(7))
    assert y.scale()<num("1e-63").l
    mc=m0+sym(num("1e-62").h)
    vv=vc+(mc-m0)*vprime
    assert M.l<mc.l<mc.h<M.h and V.l<vv.l<vv.h<V.h
    print("critical m",mc.show(60),"v",vv.show(57))
    print("K_b",secant(vv).show(54),"g_b",(secant(vv)/100).show(56))
    print("p_b",price(vv).show(54))
    slopes=[]
    rv=b*exp(-vv)*(b-r*vv-r)/((b-r*vv)*(b-r*vv))
    for cent,cap in ((c0,True),(c1,False)):
        disp=norm(gap(*cent,mc,vv,cap))/mu
        box=shifted(cent,disp)
        a,(U,K,D,lam,h,s,S,p,q,z)=gap(*box,mc,vv,cap,True)
        assert disp.h<rad.l
        slopes.append(-rv*a.d[2]/a.d[3])
        print("contact h,p",h.show(30),p.show(30))
        if not cap:
            sy=(h-q)/(h+z)
            Z=-sy*sy*kernel(q,True)[1]
            jump=(Z+lam*(price(vv)-p))/(K-p)
            print("restricted price, slope drop",Z.show(30),jump.show(30))
            assert jump.l>0 and 0<Z.l<Z.h<p.l
    delta=slopes[0]-slopes[1]
    d2=(mc*U-r)*(b-r*vv)*exp(-vv)/(H(vv)*H(vv)*rv)
    shift=d2*delta*delta/jump
    assert delta.l>0 and shift.l>0
    print("left and right derivatives of K_b(m)",*(v.show(28) for v in slopes))
    print("linear coefficient of initial segment length",delta.show(28))
    print("left minus right second derivative of first corner position",shift.show(28))


if __name__=="__main__":
    check()
