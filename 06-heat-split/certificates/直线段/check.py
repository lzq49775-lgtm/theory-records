"""Rational certificate of both ends of the straight segment, r=.99, m=.10.
Run with python -B check.py. See README.md for the two scalar gap tests.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'双端结构'))
from jets import (I, raw, G, region, exp, r, b, Jet, N, L, d_inverse,
                  marginal, bisect, E0, mid, width, size, cut)

m = I('.1')
dU = bisect(0,1,lambda x:10-9*exp(x),128)
U = b/dU
A = m*U-r
KU = A/(U-r)
V = region('.06244551578356336276955734570948',
           '.06244551578356336276955734570949')
F = region('.05058072095349744211','.05058072095349744212')
CB = (I('-2.11889828275696774329750'),I('7.48925632591050929069419'))
CF = (I('-2.11889805519476445801351'),I('7.48925650110671823496037'))
Edom,Tdom = region('-4.61','2'),region('-.11','27')
RAD,MU,ERR = I('.00005'),I('.001'),I('1e-18')
pmax = marginal(I('.067'))

def R(d):
    return (b*(1-exp(-d))-r*d)/(b-r*d)

def E(x):
    v = exp(x)
    return x.at(v,v,v) if isinstance(x,Jet) else v

def residual(x):
    v = x.v if isinstance(x,Jet) else x
    w = v*(E0(v)-1)
    if not isinstance(x,Jet): return w
    u = exp(v)
    return x.at(w,u-1,u)

class Line:
    def __init__(self,v=V,K=F):
        self.v,self.K = v,K
        self.p = marginal(v)
        self.Kb = R(v)
        self.lam = A*v/((b-r*v)*(self.Kb-self.p))
        self.theta = self.lam*self.p/(self.lam-1)

    def gaps(self,e,t,mode='test'):
        """test uses a weaker pool bound. Full gaps and derivatives use no clips."""
        direct = mode=='test'
        n,h = N(e),e+99*L(e)
        u,q = N(t,True)
        P,H,B = h-t,h+u,n+t
        if direct and (e.l>=t.u or h.u<=0 or (P-m*H).u<=0):
            return None
        if min(P.l,H.l,B.l)<=0: return False
        s = P/H
        p = -q*s*s
        S = s*(n-u)/B
        if direct and (s.u<=m.l or s.l>=r.u or p.l>=pmax.u or S.u<=self.theta.l):
            return None
        v,K,lam = self.v,self.K,self.lam
        a = (lam-1)*(n-u)-lam*self.p*B/s
        if (h+n+a).l<=0: return False
        T = u-H*a/(h+n+a)
        cap = T-N((9*h-T)/10)
        if mode=='cap': return cap
        if p.l<=0 or p.u>=G//5: return False
        d = d_inverse(p)
        J = K*(b-r*d)+r*d-b*(1-E(-d))
        if direct and J.u<=0: return None
        M = B*(S-K)*(b-U*d)
        den = M+(h+n)*J
        if den.l<=0: return False
        ty = t+P*M/den
        if mode not in ('test','fast'):
            if J.l<=0: return False
            gap = lam*b*exp(-v)*residual(v-d)
            a = a-B*(S-K)*gap/(s*J)
            if (h+n+a).l<=0: return False
            T = u-H*a/(h+n+a)
        pool = T-N(ty)
        if direct and min(cap.l,pool.l)>0: return None
        if mode=='point': return h,s,p,S,d,ty,cap,pool
        return cap,pool

def box(center,rad):
    return tuple(x+raw(-rad.u,rad.u) for x in center)

def local():
    c = Line()
    assert U.l>(b/(b/r-1)).u and c.Kb.u<F.l<F.u<KU.l
    assert c.lam.l>G and c.theta.l>I('.148').u>KU.u
    print('Kb',c.Kb.fmt(31),'Kf',F.fmt(20))
    print('lambda',c.lam.fmt(18),'p*',c.p.fmt(18),'theta',c.theta.fmt(12))
    e,t = box(CB,RAD)
    h,s,p,S,d,ty,*_ = c.gaps(e,t,'point')
    assert h.l>0 and m.u<s.l<s.u<r.l and S.l>c.theta.u and R(d).u<F.l
    assert p.l>0 and d.u<dU.l and (h-ty).l>0
    for center,key in [(CB,'cap'),(CF,'pool')]:
        def fun(z,a,b):
            return z.gaps(a,b,'cap') if key=='cap' else z.gaps(a,b,'full')[1]
        H = fun(c,Jet.e(e,True),Jet.t(t,True)).h
        det = (H[0]-MU)*(H[2]-MU)-H[1]*H[1]
        print(key,'Hessian',*[i.fmt(9) for i in H],'shifted det',det.fmt(9))
        assert (H[0]-MU).l>0 and det.l>0
        a,w = center
        grad = sum(size(i) for i in fun(c,Jet.e(a),Jet.t(w)).g)
        assert (2*grad/MU).u<ERR.l
        assert max(size(i-j).u for i,j in zip(center,CB))<RAD.l//2
        l,rh = ((Line(raw(V.l)),Line(raw(V.u))) if key=='cap'
                else (Line(V,raw(F.l)),Line(V,raw(F.u))))
        low = fun(l,a,w)-grad*grad/(2*MU)
        high = fun(rh,a,w)
        print(key,'gradient',grad.fmt(29),'lower',low.fmt(35),'upper',high.fmt(35))
        assert low.l>0 and high.u<0
    return e,t

def details():
    c = Line()
    for center in (CB,CF):
        e,t = box(center,ERR)
        h,s,p,S,d,ty,*_ = c.gaps(e,t,'point')
        k,X = h-e,b/d
        x = k/(h-t)
        n,q = N(ty,True)
        sy = (h-ty)/(h+n)
        print('h',h.fmt(15),'p',p.fmt(18),'S',S.fmt(13),'F(y)/y',sy.fmt(12))
        if center is CB:
            assert sy.u<m.l
        else:
            assert sy.l>m.u and p.u<c.p.l
            z = -q*sy*sy
            S0 = R(d)
            w = (F-S0)/(S-S0)
            slope = ((k/(h+n)-r)/(x-r)-A/(X-r)-z*(X-U)/(w*(X-r)))/(S-S0)
            jump = c.lam-slope
            assert I('1.42494e-9').u<jump.l<jump.u<I('1.42495e-9').l
            print('z',z.fmt(21),'right slope',slope.fmt(17),'jump',jump.fmt(18))
    k = I('.05')
    assert c.Kb.u<k.l<=k.u<F.l
    d = bisect(0,'.067',lambda t:k-R(t),112)
    print('g=.0005: Q',(c.lam*(k-c.p)/100).fmt(24),'Q2',(A*d/(b-r*d)/100).fmt(24))

def positive(c,e,t):
    """Mean-value test for the two gaps without clipping."""
    mode = 'fast'
    jets = c.gaps(Jet.e(e),Jet.t(t),mode)
    if not jets: return False
    a,w = mid(e),mid(t)
    center = c.gaps(a,w,mode)
    return all((z+j.g[0]*(e-a)+j.g[1]*(t-w)).l>0 for z,j in zip(center,jets))

def cover(E,T):
    c = Line()
    assert -b.u>Edom.l and (r*exp(-raw(Edom.u))).u<c.theta.l
    assert Tdom.l<-dU.u and (r*N(raw(Edom.l))/(N(raw(Edom.l))+raw(Tdom.u))).u<c.theta.l
    assert dU.l>I('.067').u and R(I('.067')).l>F.u
    stack = [(Edom,Tdom,0)]
    counts = [0]*4
    peak = 0
    while stack:
        e,t,depth = stack.pop()
        peak = max(peak,depth)
        if E.l<=e.l<=e.u<=E.u and T.l<=t.l<=t.u<=T.u:
            counts[0]+=1
        elif c.gaps(e,t) is None:
            counts[1]+=1
        elif max(width(e),width(t))<G//8 and positive(c,e,t):
            counts[2]+=1
        else:
            if depth>=70: raise ArithmeticError((e.fmt(16),t.fmt(16),counts))
            counts[3]+=1
            if width(e)>width(t):
                stack.extend((a,t,depth+1) for a in cut(e))
            else:
                stack.extend((e,a,depth+1) for a in cut(t))
    assert sum(counts[:3])==counts[3]+1
    print('PASS. Central, direct, mean value, splits',counts,'max depth',peak)

if __name__=='__main__':
    Ebox,Tbox = local()
    details()
    cover(Ebox,Tbox)
