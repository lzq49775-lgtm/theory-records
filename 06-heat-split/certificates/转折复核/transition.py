"""Independent transition proof for r=.99, m=.5. Run with -B and no -O."""
from bounds import G, I, A, pt, num, seg, val, sym, exp, kernel, rel, price, invert, increasing_root

r = num(".99")
m = num(".5")
b = increasing_root(4,5,lambda x: exp(x)-100)
dU = increasing_root(0,1,lambda x: exp(x)-2)
U = b/dU
P = m*U-r
KU = P/(U-r)
pU = price(dU)
assert (b/r-1).l>dU.h and pU.h<KU.l
e0 = num("-3.197217797385769825909119152381926064512260361292163315811962433118059")
t0 = num("1.958933716277172151073607181932295468229054827986350298154605795353659")
kl = num(".40856853317771456390537590538120710476388510568862401190881539876772")
kh = kl+num("1e-68")
ka = num(".40856853317771456390537590538")
kb = num(".40856853317771456390537590539")
assert ka.h<kl.l<kh.h<kb.l
assert kh.h-kl.l==G//10**68 and kb.h-ka.l==G//10**29
rad = num(".00001")
E,T = e0+sym(rad.h), t0+sym(rad.h)
MU = num(".005")


def secant(d):
    return 1-b*exp(-d)/(b-r*d)


def two(d):
    return P*d/(b-r*d)


def h0(e): return e+99*kernel(-e)


class Slab:
    def __init__(self,k):
        self.k = k
        assert k.h<KU.l
        self.v = seg(*(increasing_root(".68",".69",lambda x: secant(x)-pt(j),246) for j in (k.l,k.h)))
        assert self.v.h<dU.l
        self.pk = price(self.v)
        self.D = two(self.v)
        self.C = P*b/(b-r*self.v)
        self.E = b*exp(-self.v)
        self.R = r*(1-k)
        self.lam = self.C/(self.E-self.R)
        self.loss = k-self.D
        self.theta = k+self.loss/(self.lam-1)
        assert self.pk.h<pU.l and self.lam.l>G and self.loss.l>0
        assert self.theta.l>num(".4125").h>KU.h

    def gap(self,e,t,clip=False,fine=False,witness=False):
        """Sign of J*(adjusted slope - D) - C*(S-K).
        On the capped side substitute a lower bound for the flow coordinate."""
        n = kernel(e)
        u,du = kernel(t,True)
        if clip:
            if e.l>=t.h: return "x"
            h = seg(h0(pt(e.l)),h0(pt(e.h)))
            if h.h<=0 or h.h<=2*t.l+u.l: return "h"
            h = I(max(0,h.l),h.h)
        else:
            h = h0(e)
        B = n+t
        D = h+u
        if val(D).l<=0 or val(B).l<=0: return None
        s = 1-(t+u)/D
        if clip:
            if s.l>=r.h or s.h<=m.l: return "s"
            s = I(max(m.l,s.l),min(r.h,s.h))
        S = s*(n-u)/B
        if clip:
            if S.h<=self.theta.l: return "S"
            S = I(max(S.l,self.theta.l),S.h)
        p = -s*s*du
        if clip:
            if p.l>=self.pk.h: return "p"
            p = I(p.l,min(self.pk.h,p.h))
        if val(p).l<=0 or val(p).h>=G//4: return None
        d = invert(p,fine)
        j = self.v-d
        if clip: j = I(max(j.l,0),j.h)
        J = self.E*rel(j)-self.R
        R = (self.C-J)*(S-self.k)-J*self.loss
        if clip and R.h<=0: return "slope"
        B0 = h+n
        if val(B0).l<=0: return None
        V = B*(S-self.k)*(b-U*d)/B0
        if val(j*J+V).l<=0: return None
        ty = t+(h-t)*V/(j*J+V)
        tc = (h-u)/2
        if val(ty).scale()>120*G or val(tc).scale()>120*G: return None
        def test(q):
            z = kernel(q)
            if val(h+z).l<=0: raise ZeroDivisionError
            return J*s*(u-z)*B0/(B*(h+z))-R
        a,c = test(ty),test(tc)
        if witness:
            return a,c,h,s,S,p,d,ty
        if clip and min(a.l,c.l)>0: return "direct"
        return a,c


def norm(v):
    return pt(sum(z.scale() for z in v.d))


def center(k):
    return k.gap(A.axis(e0,0),A.axis(t0,1),fine=True)[0]


def local():
    box = Slab(seg(ka,kb))
    a,c,h,s,S,p,d,ty = box.gap(E,T,fine=True,witness=True)
    print("h, s, S, K_U, theta",*(v.show(7) for v in (h,s,S,KU,box.theta)))
    print("cap lower bound",c.show(10))
    k = h-E
    x,y = k/(h-T),k/(h-ty)
    sy = (h-ty)/(h+kernel(ty))
    assert h.l>0 and s.l>m.h and s.h<r.l and x.l>G and p.l>0
    assert S.l>KU.h and p.h<box.pk.l and d.h<box.v.l and secant(d).h<box.k.l
    assert y.l>x.h and sy.l>m.h and c.l>0
    q = box.gap(A.axis(E,0,second=True),A.axis(T,1,second=True),fine=True)[0]
    u,v,w = q.hess()
    det = (u-MU)*(w-MU)-v*v
    print("H11,H12,H22,shifted det",*(t.show(9) for t in (u,v,w,det)))
    assert (u-MU).l>0 and det.l>0
    L = norm(center(box))
    print("central gradient norm (x 1e25)",(L*10**25).show(10))
    assert L.h*2<(MU*rad).l
    for lower,upper,n in [(ka,kb,33),(kl,kh,73)]:
        l = center(Slab(lower))
        lb = l.c-norm(l)*norm(l)/(2*MU)
        ub = center(Slab(upper)).c
        print("lower bound, upper witness",lb.show(n),ub.show(n))
        assert lb.l>0 and ub.h<0


if __name__=="__main__":
    local()
