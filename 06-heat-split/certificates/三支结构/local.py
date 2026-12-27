"""Verify the local chart h,p at the stated fixed r,m,g by integer enclosures."""
from common import *
from functools import lru_cache


def verify_geometry():
    tbox=region('1.7','2.0')
    xibox=region('3.23','3.35')
    assert hj(raw(xibox.u)).u<H.l and hj(raw(xibox.l)).l>H.u
    # v increases in h and decreases in t, s likewise.
    assert point(raw(tbox.l),raw(xibox.u))[2].l>V.u
    assert point(raw(tbox.u),raw(xibox.l))[2].u<V.l
    assert point(raw(tbox.u),raw(xibox.u))[1].l>m.u
    assert (1/C-I('3.14')).l>0
    stack=[(tbox,xibox,0)]
    nodes=depth=0
    jhbox,jvbox=region('-.008','.006'),region(-1,1)
    while stack:
        t,xi,n=stack.pop()
        nodes+=1
        depth=max(depth,n)
        assert n<40,(t.fmt(),xi.fmt(),[s.fmt() for s in geometry(t,xi)])
        h,s,v,_=point(t,xi)
        if v.l>V.u or v.u<V.l or h.l>H.u or h.u<H.l:
            continue
        x=(h+xi)/(h-t)
        if x.l>I('1.5').u and t.u-t.l<S//80 and xi.u-xi.l<S//80:
            J,Jh,Jhh,Jv=geometry(t,xi)
            if (inside(Jh,jhbox) and Jhh.l>I('.00575').u and inside(Jv,jvbox)
                and inside(J,region('3.1','3.23'))):
                continue
        if t.u-t.l>xi.u-xi.l:
            stack.extend((d,xi,n+1) for d in split(t))
        else:
            stack.extend((t,d,n+1) for d in split(xi))
    print(f'Geometry: nodes={nodes}, depth={depth}')
    print('x>1.5, s>m, 3.1<j<3.23; -.008<jh<.006, jhh>.00575, |jv|<1.')


@lru_cache(maxsize=4096)
def root0(price):
    return bisect(6,8,lambda x:1-(1+b/x)*exp(-b/x)-raw(price),90)


def chart(p,q):
    x=region(root0(p.u),root0(p.l))
    F=x*(1-exp(-b/x))
    T0=F-r-p*(x-r)
    W=R*(K-p)-T0
    assert W.l>0
    lam=(q*R-A)/W
    z=q-lam*(K-p)
    fpp=-b*b*exp(-b/x)/(x*x*x)
    u=-(x-U)/W
    up=u*u-1/(W*fpp)
    zp=lam*(1-u*(K-p))
    zpp=lam*(2*u-(up+u*u)*(K-p))
    return z,lam,u,up,zp,zpp


def verify_chart():
    assert (pU-raw(P.u)).l>0
    assert chart(raw(P.l),Q)[0].u<I('.1272').l
    assert chart(raw(P.u),Q)[0].l>I('.1303').u
    stack=[(P,0)]
    nodes=depth=0
    while stack:
        p,n=stack.pop()
        nodes+=1
        depth=max(depth,n)
        assert n<30,(p.fmt(),[v.fmt() for v in chart(p,Q)])
        z,lam,u,up,zp,zpp=chart(p,Q)
        delta=p-z
        x=region(root0(p.u),root0(p.l))
        F=x*(1-exp(-b/x))
        cond=(inside(z,V) and inside(zp,region(2,'2.2')) and delta.l>I('.006').u
              and ((lam-1)*(1-p)-delta).l>0 and zpp.u<0
              and (-1-zp*zp-I('3.14')*zpp-up).l>I(19).u
              and ((F-r)/(x-r)-K).u<0)
        if cond:
            # e^((p-z)/C1)-lam is strictly convex. Its tangent is checked below.
            D2=exp(delta/C1)*(((1-zp)/C1)*((1-zp)/C1)-zpp/C1)-lam*(up+u*u)
            if D2.l>0:
                continue
        stack.extend((part,n+1) for part in split(p))
    p0=I('.135667')
    for q in split(Q):
        z,lam,u,_,zp,_=chart(p0,q)
        E=exp((p0-z)/C1)
        assert (E-lam+(P-p0)*(E*(1-zp)/C1-lam*u)).l>0
    jh=region('-.008','.006')
    cross=jh-region(2,'2.2')*jh
    cap=raw(max(-cross.l,cross.u))
    assert ((19-1)*(I('.006')*I('.00575')-I('.000002'))-cap*cap).l>0
    print('Mixed derivative enclosure:',cross.fmt(6))
    print(f'Local chart: nodes={nodes}, depth={depth}')
    print('2<z_prime<2.2, delta>.006, z_pp<0, Hessian of log gap > diag(1,.000002).')


def response(v,xi):
    def at(price):
        return bisect('1.7','2',lambda t:point(t,xi)[2]-raw(price),104)
    t=region(at(v.u),at(v.l))
    h,s,_,score=point(t,xi)
    l,lp=kernel(t)
    k=h+xi
    kp=1-1/(1+99*kernel(-xi)[1])
    B0=1/(h+l-t)-v/(h-t)
    T=k*B0-r*(1-v)
    Th=kp*B0-k*lp/((h+l-t)*(h+l-t))
    return T,Th,1/(score-v)


def center(q):
    p=P0
    xi=XI0
    z,lam,u,_,zp,_=chart(p,q)
    T,Th,j= response(p,xi)
    Vz,Vh,jz=response(z,xi)
    ratio=Vz/(lam*T)
    Fp=j-zp*jz-u
    Fh=Vh/Vz-Th/T
    return ratio,Fp,Fh


def verify_center():
    p0=P0
    h0=hj(XI0)
    assert (p0-raw(P.l)).l>I('.0007').u and (raw(P.u)-p0).l>I('.0007').u
    assert (h0-raw(H.l)).l>I('.47').u and (raw(H.u)-h0).l>I('.47').u
    # Gradients bound the displacement of the value relative to the center.
    for q in (raw(Q.l),raw(Q.u),Q):
        ratio,gp,gh=center(q)
        print('q/K', (q/K).fmt(20),'R-1',(ratio-1).fmt(21),'Fp',gp.fmt(19),'Fh',gh.fmt(19))
    ratio=center(raw(Q.l))[0]
    assert ((ratio-1)/ratio-I('1e-18')).l>0
    assert (center(raw(Q.u))[0]-1).u<0
    assert inside(gp,region('-3e-15','3e-15')) and inside(gh,region('-2e-16','2e-16'))
    err=gp*gp+gh*gh/I('.000002')
    assert err.u<I('3e-26').l
    assert (I('.0007')*I('.0007')/4-err).l>0
    assert (I('.47')*I('.47')*I('.000002')/4-err).l>0
    assert (raw(P.l)+1/I('3.23')-K).l>0


def describe():
    # Bound displacement from the center by strong convexity.
    dp=I('4e-13')
    dh=I('3e-10')
    assert (dp*dp/4-I('3e-26')).l>0 and (dh*dh*I('.000002')/4-I('3e-26')).l>0
    p=P0+region(-dp,dp)
    h=hj(XI0)+region(-dh,dh)
    xi=XI0+region('-4e-11','4e-11')
    assert hj(raw(xi.u)).u<h.l and hj(raw(xi.l)).l>h.u
    def one(v):
        def solve(price,u):
            return bisect('1.7','2',lambda t:point(t,raw(u))[2]-raw(price),92)
        t=region(solve(v.u,xi.u),solve(v.l,xi.l))  # v increasing in h, h decreasing in xi
        x=(h+xi)/(h-t)
        T=(h+xi)/(h+kernel(-t)[0])-r-v*(x-r)
        return x,T
    z,lam,*_=chart(p,Q)
    x0=region(root0(p.u),root0(p.l))
    T0=x0*(1-exp(-b/x0))-r-p*(x0-r)
    x,T=one(p)
    y,_=one(z)
    det=(x-r)*T0-(x0-r)*T
    w0=a*((K-p)*(x-r)-T)/det
    wh=a*(T0-(K-p)*(x0-r))/det
    winf=1-w0-wh
    for name,value in zip('p z lambda h xi x0 x y w0 wh winf'.split(),[p,z,lam,h,xi,x0,x,y,w0,wh,winf]):
        print(name,value.fmt(13))
    assert min(w0.l,wh.l,winf.l)>0


if __name__=='__main__':
    verify_geometry()
    verify_chart()
    verify_center()
    describe()
    print('PASS')
