"""One-sided derivatives from the unsimplified three-device objective."""
from transition import (Slab, A, seg, num, sym, exp, invert, e0, t0, kl, kh, b, r,
                        U, m, G, P, MU, secant, two, center, norm)


def N(x):
    assert x.c.l>0 or x.c.h<0
    return x/(exp(x)-1)


def Np(x):
    assert x.c.l>0 or x.c.h<0
    q = exp(x)
    return (q-1-x*q)/((q-1)*(q-1))


def slopes():
    box = Slab(seg(kl,kh))
    uncertainty = norm(center(box))/MU
    assert uncertainty.h<num("1e-62").l
    print("K_b",box.k.show(68))
    print("g_b",(box.k/100).show(70))
    print("distance to centre (< 1e-62), bound times 1e64",(uncertainty*10**64).show(8))
    e,t,K = (A.axis(x,i,n=3,second=True) for i,x in
             enumerate((e0+sym(uncertainty.h),t0+sym(uncertainty.h),box.k)))
    h = e+99*e/(1-exp(-e))
    k = h-e
    x = k/(h-t)
    F = k/(h+N(t))
    p = -(F/x)*(F/x)*Np(t)
    d = invert(p,True)
    X = b/d
    S0 = (X*(1-exp(-d))-r)/(X-r)
    S = (F-r)/(x-r)
    w = (K-S0)/(S-S0)
    w0 = (1-w)/(100*(X-r))
    w1 = w/(100*(x-r))
    w2 = 1-w0-w1
    y = x+(X-U)*w0/w1
    Fy = k/(h+N(h-k/y))
    z = -(Fy/y)*(Fy/y)*Np(h-k/y)
    W = 100*(w0*P+w1*(Fy-r))
    assert all(s.c.l>0 for s in (w0,w1,w2,x-1,X-U,y-x,Fy/y-m,z,p-z))
    assert p.c.h<box.pk.l
    # Differentiate the two-device response parametrically, K = secant(v).
    v = A.axis(box.v,0,n=1,second=True)
    B,D = secant(v),two(v)
    assert B.d[0].l>0
    left = D.d[0]/B.d[0]
    left2 = (D.hess()[0]-left*B.hess()[0])/(B.d[0]*B.d[0])
    # Right branch is the stationary envelope. No derivative of any minimizer
    # occurs in the first derivative. It contributes to the second derivative.
    right = W.d[2]
    u,v,q,i,j,k2 = W.hess()
    det = u*q-v*v
    assert u.l>0 and det.l>0 and k2.h<0
    correction = (q*i*i-2*v*i*j+u*j*j)/det
    right2 = k2-correction
    assert correction.l>0 and right2.h<0<left2.l
    assert num("1.573686076").h<left.l<left.h<num("1.573686078").l
    assert num("1.138").h<right.l<right.h<num("1.142").l
    assert all(s.l<=0<=s.h for s in (W.c-box.D,W.d[0],W.d[1]))
    dual = (P-z.c*(U-r))/((X.c-r)*(S0.c-p.c))
    assert dual.l<=right.h and right.l<=dual.h
    print("W Hessian H11 and det", u.show(10),det.show(10))
    for name,x in (("Y'_left",left),("Y'_right",right),("jump",left-right),
                   ("Y''_left",left2),("Y''_right",right2),("W_KK",k2),
                   ("Q''_left",100*left2),("Q''_right",100*right2)):
        assert x.width()<G//10**48
        print(name,x.show(45))
    for name,s in (("h",h),("p",p),("z",z),("w0",w0),("w1",w1),("winf",w2)):
        print(name,s.c.show(23))


if __name__=="__main__":
    slopes()

