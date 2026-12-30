"""Independent diagnostics for the reduced search. Uses the effectiveness formula.
No interval certificate is based on these binary64 tests.
"""
from math import expm1, isclose, fsum
from random import Random
from direct import Model

def hot(power,x,h):
    # power is k = UA/nominal cold capacity flow.
    if not x:return 0.
    if h==0:return -x*expm1(-power/x)
    v=power/h
    c,d=sorted((x,v))
    z=power*(1/c-1/d)
    if abs(z)<1e-9:
        return c*power/(power+c)
    drop=-expm1(-z)
    return c*drop/((1-c/d)+(c/d)*drop)

def check_net(z,K,constrained):
    c=z.model
    (a,b,d),free,cap=z.flows(K)
    weights=(a,b,d)
    nominal=hot(z.k,1,z.h)
    assert min(a,b,d)>0 and abs(nominal-c.r)<2e-12
    ap=cap if constrained else free
    assert abs(fsum(w*x for w,x in zip(weights,ap))-1)<2e-12
    assert ap[2]+2e-12>=c.r
    def P(x,y):
        return (a*(hot(c.b,x,0)-c.r)+b*(hot(z.k,y,z.h)-c.r))
    direct=c.a*(z.W(K) if constrained else K)
    assert abs(P(*ap[:2])-direct)<1e-12
    # The saturated donor has unit marginal up to r then a plateau.
    # Thus the finite receivers have available mass exactly 1-d*r, or
    # both are at their own flow limits. Solve the resulting concave
    # primal by an independent one-dimensional search without using p.
    total=1-d*c.r
    lo,hi=0.,total/a
    if constrained:
        def limit(k,h):
            low,high=1.,2.
            while hot(k,high,h)>c.m*high:high*=2
            for _ in range(60):
                v=(high+low)/2
                if hot(k,v,h)>c.m*v:low=v
                else:high=v
            return high
        ca,cb=limit(c.b,0.),limit(z.k,z.h)
        assert abs(ca-c.U)<1e-9 and abs(cb-z.cap)<1e-9
        if a*ca+b*cb<=total:
            val=P(ca,cb)
            assert abs(val-direct)<1e-11
            return abs(val-direct)
        lo=max(lo,(total-b*cb)/a)
        hi=min(hi,ca)
    def obj(x):return P(x,max(0.,(total-a*x)/b))
    for _ in range(90):
        x=(2*lo+hi)/3;y=(lo+2*hi)/3
        if obj(x)<obj(y):lo=x
        else:hi=y
    ans=obj((lo+hi)/2)
    assert abs(ans-direct)<1e-11
    return abs(ans-direct)

def main():
    rng=Random(20261227)
    pool=full=beats=0
    err=0.
    for r,m in ((.99,.5),(.99,.15),(.95,.35),(.92,.12),(.9,.03),(.8,.08),(.91,.16),(.7,.35)):
        c=Model(r,m)
        for _ in range(600):
            z=c.trial(rng.uniform(.02,.9999),rng.uniform(.001,.999))
            if z is None or z.S<=z.S0+.00001:continue
            t=rng.choice((.002,.12,.33,.65,.9,.995))
            K=z.S0+t*(z.S-z.S0)
            err=max(err,check_net(z,K,False),check_net(z,K,True))
            w,free,after=z.flows(K)
            if after[1]==z.cap:full+=1
            else:pool+=1
            assert z.W(K)<K+1e-13
            if c.U>c.star:
                if z.W(K)<c.two(K)-1e-11:
                    beats+=1
                    assert z.S>c.KU and z.transition()<=K+1e-9
    assert pool and full and beats
    c=Model(.99,.5)
    K=.0044/c.a
    q,z=c.optimize(K,29)
    assert z is not None and abs(q/K-.99950576138942273568)<3e-13
    assert .00001<z.p<c.pU
    b,bz=c.optimize(None,29)
    assert .40856853<b<.40856854
    assert abs(bz.W(b)-c.two(b))<1e-12
    print("Two primal optimizations per network. Full cap",full,"interior",pool,"beats pair",beats)
    print("Worst absolute discrepancy",format(err,'.3g'))
    print("K=.44 retention",format(q/K,'.14f'),"transition candidate",format(b,'.14f'))
    print("PASS numerical consistency checks. Global claims need separate proofs.")
if __name__=='__main__':main()
