"""Independent arithmetic proof for r=.99, m=.1. See README.md for the sign tests."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"转折复核"))
from bounds import A, G, I, exp, increasing_root, invert, kernel, num, price, pt, seg, sym, val

r = num(".99")
m = num(".1")
b = increasing_root(4,5,lambda x:exp(x)-100)
dU = increasing_root(".1",".11",lambda x:9*exp(x)-10)
U = b/dU
C = m*U-r
KU = C/(U-r)
Vlo = num(".0624455157835633627695573457094800459178721530263248997176534649236")
Vhi = Vlo+num("1e-67")
Flo = num(".050580720953497442118503559552820070122345327677188859612")
Fhi = Flo+num("1e-57")
V,F = seg(Vlo,Vhi),seg(Flo,Fhi)
assert V.width()==G//10**67 and F.width()==G//10**57
cb = (num("-2.11889828275696774329750583526387239829243861724797818639050205805726"),
      num("7.48925632591050929069418510908651007463330333123374694141389679560448"))
cf = (num("-2.11889805519476445801350751591342722989762144084560948747088513007974"),
      num("7.48925650110671823496037255673787769483870364121055524832950048426819"))
rad = num(".00001")
E,T = [x+sym(rad.h) for x in cb]
mu = num(".0008")
pmax = price(num(".067"))


def S0(d): return 1-b*exp(-d)/(b-r*d)
def two(d): return C*d/(b-r*d)
def H0(d): return b*exp(-d)-r*(1-price(d))
def hot(e): return e+99*kernel(-e)


def cap_coord(h):
    """Solve q+m N(q)=(1-m)h and propagate derivatives by implicit differentiation."""
    a = val(h)
    q = seg(*(increasing_root(23,25,lambda x:x+m*kernel(x)-(1-m)*pt(k),264)
              for k in (a.l,a.h)))
    if not isinstance(h,A): return q
    w = kernel(A.axis(q,0,1,True))
    dg = 1+m*w.d[0]
    assert dg.l>0
    d = (1-m)/dg
    return h.compose(q,d,-m*w.hess()[0]*d*d/dg)


class Line:
    def __init__(self,v=V,K=F):
        self.K,self.v = K,v
        self.beg = S0(v)
        self.p = price(v)
        self.lam = C/H0(v)
        self.theta = self.lam*self.p/(self.lam-1)
        assert v.l>0 and v.h<num(".067").l<dU.l<(b/r-1).l
        assert self.beg.h<K.l<=K.h<S0(num(".067")).l
        assert K.h<KU.l and KU.h<num(".148").l<self.theta.l
        assert self.lam.l>G

    def gap(self,e,t,clip=False,exact=False,details=False):
        n = kernel(e)
        u,du = kernel(t,True)
        if clip:
            if e.l>=t.h: return "x"
            h = seg(hot(pt(e.l)),hot(pt(e.h)))
            if h.h<=0 or 9*h.h<=10*t.l+u.l: return "h"
            h = I(max(h.l,0),h.h)
        else:
            h = hot(e)
        B = n+t
        D = h+u
        if min(val(B).l,val(D).l,val(h+n).l)<=0: return
        s = 1-(t+u)/D
        if clip:
            if s.h<=m.l or s.l>=r.h:return "s"
            s = I(max(m.l,s.l),min(r.h,s.h))
        if val(s).l<=0:return
        S = s*(n-u)/B
        if clip:
            if S.h<=self.theta.l:return "S"
            S = I(max(S.l,self.theta.l),S.h)
        p = -du*s*s
        if clip:
            if p.l>=pmax.h:return "price"
            p = I(p.l,min(p.h,pmax.h))
        if val(p).l<=0 or val(p).h>=G//4:return
        d = invert(p,exact)
        sep = self.K-S0(d)
        if clip:
            if sep.h<=0:return "left"
            sep = I(max(0,sep.l),sep.h)
        V0 = B*(S-self.K)*(b-U*d)
        den = V0+(h+n)*sep*(b-r*d)
        if val(den).l<=0:return
        ty = t+(h-t)*V0/den
        if val(ty).scale()>120*G:return
        if exact:
            assert val(sep).l>0
            q = cap_coord(h)
        else:
            q = (1-m)*h-m*u
            q = (1-m)*h-m*kernel(q)
        zc,zy = kernel(q),kernel(ty)
        scale = B/(s*(h+n))
        excess = (self.lam-1)*(S-self.theta)
        hc = u-zc-(h+zc)*scale*excess
        if exact:
            j = self.v-d
            a = exp(val(j))
            u0,u1 = pt(val(j).l),pt(val(j).h)
            r0,r1 = exp(u0)-1-u0,exp(u1)-1-u1
            residual = I(0 if u0.l<=0<=u1.h else min(r0.l,r1.l),max(r0.h,r1.h))
            if isinstance(j,A): residual = j.compose(residual,a-1,a)
            credit = self.lam*b*exp(-self.v)*residual/(b-r*d)
            excess = excess-credit*(S-self.K)/sep
        hy = u-zy-(h+zy)*scale*excess
        if details: return hc,hy,h,s,p,d,S,ty,q
        if clip and min(hc.l,hy.l)>0:return "direct"
        return hc,hy


def norm(j):return pt(sum(x.scale() for x in j.d))


def centered(model,c,i):
    a,t = c
    return model.gap(A.axis(a,0),A.axis(t,1),exact=True)[i]


def local():
    model = Line()
    hc,hy,h,s,p,d,S,ty,q = model.gap(E,T,exact=True,details=True)
    print("K_b",model.beg.show(66),"K_f",F.show(57))
    print("slope",model.lam.show(56),"p*",model.p.show(56))
    print("theta",model.theta.show(16),"S",S.show(8))
    assert E.h<T.l and s.l>m.h and s.h<r.l and p.l>0 and d.h<dU.l
    assert h.l>ty.h and h.l>q.h and q.l>T.h and S.l>model.theta.h
    assert (F-S0(d)).l>0
    jets = model.gap(A.axis(E,0,second=True),A.axis(T,1,second=True),exact=True)
    errors = []
    for i,j in enumerate(jets):
        x,y,z = j.hess()
        det = (x-mu)*(z-mu)-y*y
        print("H11,H12,H22,shifted det",*(v.show(11) for v in (x,y,z,det)))
        assert (x-mu).l>0 and det.l>0
        ctr = (cb,cf)[i]
        assert max((c-a).scale() for c,a in zip(ctr,cb))<rad.l//2
        grad = norm(centered(model,ctr,i))
        err = grad/mu
        print("displacement bound x 1e50",(err*10**50).show(10))
        assert 4*err.h<rad.l and err.h<num("1e-57").l
        low,high = [(Line(Vlo),Line(Vhi)),(Line(V,Flo),Line(V,Fhi))][i]
        lb = centered(low,ctr,i).c-grad*grad/(2*mu)
        ub = centered(high,ctr,i).c
        print("lower and upper x 1e68",(lb*10**68).show(9),(ub*10**68).show(9))
        assert lb.l>0 and ub.h<0
        errors.append(err)
    return errors


if __name__=="__main__":
    local()
