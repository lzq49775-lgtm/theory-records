"""Refine the switch data after the global lowest-pair proof in boundary.py."""
from boundary import (Boundary, KL, KH, E0, T0, MU, I, G, Jet, span, size,
                      raw, U, r, b, A, N, secant, marginal)

def main():
    c=Boundary(span(KL,KH))
    g=c.eval(Jet.e(E0),Jet.t(T0),'ad')[1].g
    delta=sum(size(x) for x in g)/MU
    assert delta.u*10**25 < G
    eta=E0+raw(-delta.u,delta.u)
    t=T0+raw(-delta.u,delta.u)
    cap,pool,s,h,p,S,d,ty,_=c.eval(eta,t,'point')
    x=(h-eta)/(h-t)
    X=b/d
    y=(h-eta)/(h-ty)
    F=(h-eta)/(h+N(ty))
    z=-N(ty,True)[1]*(F/y)*(F/y)
    tau=(c.K-secant(d))/(S-secant(d))
    w0=(1-r)*(1-tau)/(X-r)
    w1=(1-r)*tau/(x-r)
    w2=1-w0-w1
    right=((F-r)/(x-r)-A/(X-r)-z*(X-U)/(tau*(X-r)))/(S-secant(d))
    pair=b/c.v
    wpair=(1-r)/(pair-r)
    assert c.slope.l>right.u>G
    assert cap.l>0 and p.u<c.pb.l and pool.l<0<pool.u
    assert z.l>0 and z.u<p.l and y.l>x.u
    print("K in",c.K.fmt(29),"and displacement <=",delta.fmt(29))
    entries=(("g_b",(1-r)*c.K),("Q(g_b)",(1-r)*c.D),("retention",c.D/c.K),
             ("left",c.slope),("right",right),("jump",c.slope-right),
             ("two-unit price",c.pb),("two-unit free flow",pair),
             ("two-unit weight",wpair),("p",p),("z",z),("h",h),("s",s),
             ("iso-free",X),("iso-capped",U),("free",x),("capped",y),
             ("w_0",w0),("w_h",w1),("w_infinity",w2))
    for name,val in entries:
        assert val.l>0 and (val.u-val.l)*10**18<G, name
        print(name,val.fmt(19))
    print("PASS. Refined contact data conditional on the global coverage in boundary.py.")
if __name__=="__main__": main()
