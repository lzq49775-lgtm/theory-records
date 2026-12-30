"""Integer-enclosure certificate of the first transition at r=.99, m=.5.
No optimizer and no external data needed. See 区间证书.md for the reduction.
"""
from jets import (I, raw, G, exp, exp1, r, m, b, U, A, RU, pU, Jet, N, L, exprel,
                  d_inverse, marginal, bisect, mid, width, size, cut, span, region)
import sys
if not __debug__: raise RuntimeError("Do not disable assertions")

KL=I(".40856853317771456390537590538")
KH=I(".40856853317771456390537590539")
E0=I("-3.19721779738576982590911915238")
T0=I("1.95893371627717215107360718193")
Edom=region("-4.61","1")
Tdom=region("-.70","7")

def secant(v):
    return (b*(1-exp(-v))-r*v)/(b-r*v)

class Boundary:
    def __init__(self,K):
        self.K=K
        self.v=span(*(bisect('.68','.69',lambda v:raw(k)-secant(v),112)
                    for k in (K.l,K.u)))
        self.pb=marginal(self.v)
        self.C=b*exp(-self.v)
        self.R=r*(1-K)
        self.D=A*self.v/(b-r*self.v)
        self.JN=A*b/(b-r*self.v)
        self.loss=K-self.D
        self.slope=self.JN/(self.C-self.R)
        self.theta=K+self.loss/(self.slope-1)
        assert self.slope.l>G and self.theta.l>I('.4125').u>RU.u
        assert self.loss.l>0 and self.v.u<(b/U).l

    def eval(self,e,t,mode='box'):
        """Return None only for a rigorously excluded or solved cell.
        'ad' gives extensions to a full local box for a mean-value test.
        'point' returns auxiliary quantities for the crossing witness.
        'delta' differentiates in the K coordinate at fixed eta,t.
        """
        clip=mode=='box'
        if clip and e.l>=t.u: return None
        n=N(e)
        h=e+99*L(e)
        if clip:
            if h.u<=0:return None
            h=raw(max(h.l,0),h.u)
        u,q=N(t,True)
        if clip:
            # h >= 2 t + N(t) at s >= 1/2, and t >= eta.
            if h.u<2*t.l+u.l: return None
            if (t+u).l<=0:return False
        P=h-t
        D=h+u
        B=n+t
        if clip:
            if D.l<=0:return False
            s=1-(t+u)/D
            if s.u<=m.l or s.l>=r.u: return None
            s=raw(max(s.l,m.l),min(s.u,r.u))
            # n+t >= n+eta = L(eta)
            B=raw(max(B.l,(e.l+N(raw(e.l)).l)),B.u)
        else:
            if B.l<=0 or P.l<=0 or D.l<=0:return False
            s=1-(t+u)/D
        p=-s*s*q
        if clip:
            if p.l>=self.pb.u:return None
            p=raw(p.l,min(p.u,self.pb.u))
        if p.l<=0 or p.u>=G//5:
            return False
        S=s*(n-u)/B
        if clip:
            if S.u<=self.theta.l:return None
            S=raw(max(S.l,self.theta.l),S.u)
        d=d_inverse(p)
        j=self.v-d
        if clip:j=raw(max(j.l,0),j.u)
        J=self.C*exprel(j)-self.R
        if J.l<=0:return False
        chord=self.JN/J
        excess=(chord-1)*(S-self.K)-self.loss
        if clip:
            if excess.u<=0:return None
            excess=raw(max(0,excess.l),excess.u)
        if P.l<=0 or (h+n).l<=0:
            return False
        Y=S+excess
        if (P+B*Y).l<=0:return False
        target=u-B*D*excess/(P+B*Y)
        mult=B*(S-self.K)*(b-U*d)/(h+n)
        if (mult+j*J).l<=0:return False
        ty=t+P*mult/(mult+j*J)
        if mode=='ad' and (size(ty).u>32*G or size(h-target).u>64*G):
            return False   # bisect wide extensions before taking derivatives
        cap=target-N((h-target)/2)
        pool=target-N(ty)
        if clip and min(cap.l,pool.l)>0:return None
        if mode=='point':
            return cap,pool,s,h,p,S,d,ty,target
        return cap,pool

def jet_test():
    l=Boundary(KL)
    h=Boundary(KH)
    print("d_K",l.v.fmt(19),"theta",l.theta.fmt(19))
    for z in (l,h):
        out=z.eval(E0,T0,'point')
        print('price',out[4].fmt(18),'h',out[3].fmt(18),'gap',out[1].fmt(35))
        a,b=z.eval(Jet.e(E0,True),Jet.t(T0,True),'ad')
        for nm,jet in [('cap',a),('pool',b)]:
            print(nm,jet.v.fmt(15),*[t.fmt(15) for t in jet.g],*[t.fmt(15) for t in jet.h])

if __name__=='__main__' and '--probe' in sys.argv:
    jet_test()

# Values below refer to eta=t_r and t=t_s; KL and KH are per a, not per r.
RAD=I('.00001')
MU=I('.01')

def local():
    h=Boundary(span(KL,KH))
    E=E0+raw(-RAD.u,RAD.u)
    T=T0+raw(-RAD.u,RAD.u)
    cap,pool,s,ht,p,S,d,ty,target=h.eval(E,T,'point')
    assert ht.l>0 and p.l>0 and p.u<h.pb.l
    assert S.l>RU.u and d.u<h.v.l and m.u<s.l<s.u<r.l
    assert cap.l>0 and (ht-ty).l>0
    # y is below cap. Derivative of the value W at fixed p,h.
    k=ht-E; x=k/(ht-T); y=k/(ht-ty)
    F=k/(ht+N(ty)); z=-N(ty,True)[1]*(F/y)*(F/y)
    assert (F/y).l>m.u and y.l>x.u
    t=(h.K-secant(d))/(S-secant(d))
    X=b/d
    slope=((F-r)/(x-r)-A/(X-r)-z*(X-U)/(t*(X-r)))/(S-secant(d))
    print("Contact box:",E.fmt(8),T.fmt(8),"h",ht.fmt(8))
    print("One-sided slopes:",h.slope.fmt(10),slope.fmt(10))
    assert h.slope.l>I('1.57').u and I('1.10').u<slope.l<slope.u<I('1.18').l
    c,q=h.eval(Jet.e(E,True),Jet.t(T,True),'ad')
    d1,d2,d3=q.h
    det=(d1-MU)*(d3-MU)-d2*d2
    assert (d1-MU).l>0 and det.l>0
    print("Hessian minus .01 I: diagonal",d1.fmt(8),d3.fmt(8),"shifted det",det.fmt(8))
    # The strong convexity estimate for the whole K slab.
    _,q=h.eval(Jet.e(E0),Jet.t(T0),'ad')
    grad=sum(size(x) for x in q.g)
    assert (MU*RAD).l>2*grad.u
    lo,hi=Boundary(KL),Boundary(KH)
    ql=lo.eval(Jet.e(E0),Jet.t(T0),'ad')[1]
    qh=hi.eval(E0,T0,'point')[1]
    lower=ql.v-grad*grad/(2*MU)
    assert lower.l>0 and qh.u<0
    print("Pool gap at KL (lower), KH (witness)",lower.fmt(33),qh.fmt(33))
    return E,T

if __name__=='__main__' and '--local' in sys.argv:local()

def strict(cell,c):
    """Mean-value and second-order Taylor bounds on a whole rectangle."""
    e,t=cell
    second=max(width(e),width(t))<=G//60
    j=c.eval(Jet.e(e,second),Jet.t(t,second),'ad')
    if not j: return False
    u,v=mid(e),mid(t)
    x,y=e-u,t-v
    # No validity clips on the center or the derivatives.
    if second:
        w=c.eval(Jet.e(u),Jet.t(v),'ad')
    else:
        w=c.eval(u,v,'ad')
    if not w:return False
    for p,z in zip(j,w):
        if p.l>0:continue
        a,b=p.g
        if (z+a*x+b*y).l>0:continue
        if not second:return False
        a,b=z.g
        ee,et,tt=p.h
        # On the segment from the center, lower-bound the quadratic
        # form by a scalar times the squared Euclidean displacement.
        vmin=min(0,ee.l-size(et).u,tt.l-size(et).u)
        q=raw(vmin)*(size(x)*size(x)+size(y)*size(y))
        if (z.v+a*x+b*y+q/2).l<=0:return False
    return True

def cover(E,T,verbose=False):
    assert exp(raw(-Edom.l)).l>100*G
    assert exp(raw(Edom.u)).l*4>10*G
    assert Tdom.l<-(b/U).u
    assert (r*N(raw(Edom.l))/(N(raw(Edom.l))+raw(Tdom.u))).u<I('.4125').l
    c=Boundary(span(KL,KH))
    stack=[(Edom,Tdom,0)]
    counts=[0]*4
    peak=0
    while stack:
        e,t,depth=stack.pop()
        peak=max(peak,depth)
        if verbose and not sum(counts)%5000:
            print("processed",counts,"current",e.fmt(6),t.fmt(6),"max depth",peak,flush=True)
        if E.l<=e.l<=e.u<=E.u and T.l<=t.l<=t.u<=T.u:
            counts[0]+=1
            continue
        j=c.eval(e,t)
        if j is None:
            counts[1]+=1
            continue
        try:
            ok=j and max(width(e),width(t))<G//8 and strict((e,t),c)
        except Exception:
            print("ERROR",e.fmt(18),t.fmt(18),flush=True)
            raise
        if ok:
            counts[2]+=1
            continue
        if depth>86:
            raise ArithmeticError((e.fmt(17),t.fmt(17),counts))
        counts[3]+=1
        if width(e)>width(t):
            stack.extend((a,t,depth+1) for a in cut(e))
        else:
            stack.extend((e,a,depth+1) for a in cut(t))
    assert sum(counts[:3])==counts[3]+1
    print("Outside proof. Contact, direct, Taylor, splits",counts,"depth",peak)
    print("PASS. Transition K_b strictly inside",c.K.fmt(29))

if __name__=='__main__' and not {'--local','--probe'}&set(sys.argv):
    cover(*local(),verbose='--progress' in sys.argv)
