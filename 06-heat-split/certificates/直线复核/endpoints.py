"""The two contacts, three evaluations of the slope jump and the actual cap event."""
from line import (Line, cb, cf, r, m, num, seg, sym, b, U, C, V, F, H0, S0,
                  two, exp, A, kernel, invert, increasing_root, local, G)


def inner(x,lo,hi):
    assert num(lo).h<x.l<=x.h<num(hi).l, x.show(42)


def branches(xi,model,second=False):
    # Direct work with cold-side flows for both networks.
    axis = (lambda v,i:A.axis(v,i,3,True)) if second else (lambda v,i:v)
    e,t,K = axis(xi[0],0),axis(xi[1],1),axis(model.K,2)
    h = e+99*e/(1-exp(-e))
    k = h-e
    x = k/(h-t)
    Ft = k/(h+t/(exp(t)-1))
    p = (Ft/x)*(Ft/x)*((t-1)*exp(t)+1)/((exp(t)-1)*(exp(t)-1))
    d = invert(p,True)
    X = b/d
    S = (Ft-r)/(x-r)
    Sx = (X*(1-exp(-d))-r)/(X-r)
    w = (K-Sx)/(S-Sx)
    a0,ah = (1-w)/(X-r),w/(x-r)
    y = x+(X-U)*a0/ah
    q = h-k/y
    Fy = k/(h+q/(exp(q)-1))
    z = (Fy/y)*(Fy/y)*((q-1)*exp(q)+1)/((exp(q)-1)*(exp(q)-1))
    W = a0*C+ah*(Fy-r)
    if second:return W
    assert min(a0.l,ah.l,(100-a0-ah).l,(S-K).l,(K-Sx).l)>0
    c = k/(h-model.gap(*xi,exact=True,details=True)[-1])
    return h,x,c,p,S,d,X,y,Fy/y,z,W


def endpoint(errors):
    M = Line()
    inner(M.beg,".0477525227497205960120024995896",".0477525227497205960120024995897")
    inner(F,".05058072095349744211",".05058072095349744212")
    inner(M.lam,"1.012768568648370939","1.012768568648370940")
    inner(M.p,".001870423118882922",".001870423118882923")
    for i,(center,err) in enumerate(zip((cb,cf),errors)):
        xi = tuple(x+sym(err.h) for x in center)
        h,x,c,p,S,d,X,y,sy,z,W = branches(xi,M)
        print("h, p, y-c, F(y)/y",*(u.show(23) for u in (h,p,y-c,sy)))
        expected = M.lam*(F-M.p)
        if i==0:
            assert sy.h<m.l and y.l>c.h and p.l<=M.p.h and M.p.l<=p.h
            assert W.l>expected.h
            t = (X-U)*(x-r)/(X-r)
            at_cap = S0(d)+(S-S0(d))*t/(t+c-x)
            assert F.h<at_cap.l and at_cap.h<S.l
            print("K when first type reaches cap",at_cap.show(38))
            print("overestimate", (at_cap-F).show(38))
        else:
            assert sy.l>m.h and y.h<c.l and p.h<M.p.l and z.l>0
            assert W.l<=expected.h and expected.l<=W.h
            print("z (second type)",z.show(42))
            jac = branches(xi,M,True)
            assert jac.d[0].l<=0<=jac.d[0].h and jac.d[1].l<=0<=jac.d[1].h
            a,b0,c0,i0,j0,k0 = jac.hess()
            det = a*c0-b0*b0
            assert det.l>0 and a.l>0 and k0.h<0
            curvature = k0-(c0*i0*i0-2*b0*i0*j0+a*j0*j0)/det
            assert curvature.h<k0.l
            # The common contact price gives the tangent slope. The difference
            # identity avoids subtraction of two almost equal slopes.
            right = (C-(U-r)*z)/H0(d)
            jump = (z+M.lam*(M.p-p))/(F-p)
            inner(right,"1.01276856722342639","1.01276856722342647")
            inner(jump,"1.42494e-9","1.42495e-9")
            j1,j2 = M.lam-jac.d[2],M.lam-right
            assert max(j1.l,j2.l,jump.l)<=min(j1.h,j2.h,jump.h)
            assert jump.width()<G//10**44
            print("direct right Y' and right Y''",jac.d[2].show(35),curvature.show(25))
            print("jump",jump.show(40))
            print("free price drop",(M.p-p).show(37))
            print("left tangent test at F, D-Y",(two(increasing_root(".065",".067",lambda v:S0(v)-F,145))-expected).show(26))
    point = num(".05")
    q = M.lam*(point-M.p)/100
    root = increasing_root(".06",".067",lambda v:S0(v)-point,160)
    q2 = two(root)/100
    inner(q,".000487441226875406678767",".000487441226875406678768")
    inner(q2,".000487485236930617366477",".000487485236930617366478")
    print("at g=.0005",q.show(35),q2.show(35))


if __name__=="__main__":
    endpoint(local())

