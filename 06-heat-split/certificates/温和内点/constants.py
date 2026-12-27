"""Outward rational enclosures for the sharp LMTD constants (c=sqrt(2)).
The proof reducing the network to scalar inequalities is in 极限.md.
No floating point, symbolic solver, or global optimizer is used.
"""
from fractions import Fraction as Q
from functools import lru_cache
from verify import I, iv, S, expo, check

def inside(x,lo,hi):
    check(lo*S<x.lo<=x.hi<hi*S,"strict scalar enclosure")

@lru_cache(None)
def E(x):
    check(abs(x)<=4,"exp range")
    z=expo(x/4)
    return z*z*z*z

def band():
    # log(2)/2 = atanh(1/3).
    t=Q(1,3)
    n=38
    u=sum(t**(2*j+1)/(2*j+1) for j in range(n))
    v=u+t**(2*n+1)/((2*n+1)*(1-t*t))
    d=I(iv(u).lo,iv(v).hi)
    a=(1-I(expo(-v).lo,expo(-u).hi))*(1+2*d)/d
    print("delta",d.show(17),"A",a.show(17))
    return a

def cube(A):
    x=Q("1.90381369444038")
    y=x+Q(1,10**14)
    check(E(x).hi<S*(1+3*x) and E(y).lo>S*(1+3*y),"sigma_3 root")
    eta=1-I(E(-y).lo,E(-x).hi)
    sigma=eta*eta*eta/I(iv(x).lo,iv(y).hi)
    left,right=Q("0.17194073447"),Q("0.17194073448")
    inside(8*A*sigma/729,left**3,right**3)
    print("sigma3",sigma.show(12),"K3 in",I(iv(left).lo,iv(right).hi).show(11))

def M(x):
    return 1-(1+x)*E(-x)

def support():
    # g(L)=0, g'(L)>0. The exact p solves e^L*lambda*(e^p-1)=p.
    lam=Q("0.3143131040537591")
    l=Q("0.94524971475219")
    u=l+Q(1,10**14)
    g=lambda x:1-E(-x)-lam*(1+x)
    check(g(l).hi<0<g(u).lo and E(-u).lo>S*lam,"L")
    p=Q("0.410227582411")
    q=p+Q(1,10**12)
    check((lam*E(u)*(E(p)-1)).hi<S*p and (lam*E(l)*(E(q)-1)).lo>S*q,"p")
    # g decreases on [l+p, infinity).
    check(E(-l-p).hi<S*lam,"R slope")
    V=Q(g(l+p).hi,S)
    print("support lambda",lam,"V upper",iv(V).show(17))
    return lam,V

def cover(jhi,pieces):
    for low,high,s,v in pieces:
        check(M(low).lo>v*S and jhi<s,"positive denominator")
        def F(x):
            y=1-E(-x)
            return y*y*y*y-jhi*x*(M(x)-v)/s
        # |F''|<=16+2*1+4*1=22. Interpolation remainder <=22*(b-a)^2/8.
        stack=[(low,high,F(low),F(high),0)]
        leaves=depth=0
        while stack:
            left,right,fl,fr,d=stack.pop()
            if max(fl.hi,fr.hi)+22*S*(right-left)**2/8<0:
                leaves+=1
                depth=max(depth,d)
                continue
            check(d<36 and fl.hi<0 and fr.hi<0,"refine support interval")
            mid=(left+right)/2
            fm=F(mid)
            stack.extend([(left,mid,fl,fm,d+1),(mid,right,fm,fr,d+1)])
        print("covered",low,"to",high,"subintervals",leaves,"max depth",depth)

def quartic(A):
    # An admissible pulse with slightly more than M(a).
    l,p,a=Q("0.9452497147522"),Q("0.4102275824112"),Q("0.9087862529591")
    m=1-E(-p)-p*E(-l-p)
    B=p+l*(1-E(-p))
    check(m.lo>M(a).hi,"pulse lower bound")
    eta=1-E(-a)
    J=eta*eta*eta*eta/(a*B)
    jlo,jhi=Q("0.19190412522"),Q("0.19190412523")
    check(J.lo>jlo*S,"J lower")
    lam,V=support()
    # J(a) <= 2*min(a,1/a)/3 by B>=3M. Only [1/4,4] remains.
    check(jhi>Q(1,6),"tails")
    cover(jhi,[(Q(1,4),Q(1,2),Q(1,3),Q(0)),(Q(1,2),Q(4),lam,V)])
    left,right=Q("0.21521410237"),Q("0.21521410238")
    inside(A*I(iv(jlo).lo,iv(jhi).hi)/128,left**4,right**4)
    print("J in",I(iv(jlo).lo,iv(jhi).hi).show(11),"K4 in",I(iv(left).lo,iv(right).hi).show(11))

def monotone(A):
    # kappa0=max M(u)/u = u*exp(-u). Its optimizer is to the right of 1.
    p=Q("1.79328213290076")
    q=p+Q(1,10**14)
    check(E(p).hi<S*(1+p+p*p) and E(q).lo>S*(1+q+q*q),"monotone root")
    kl,ku=Q("0.29842560752563"),Q("0.29842560752565")
    inside(I((q*E(-q)).lo,(p*E(-p)).hi),kl,ku)
    a=Q("0.92227740633883")
    eta=1-E(-a)
    J=kl*eta*eta*eta*eta/(a*M(a))
    jlo,jhi=Q("0.18078333468"),Q("0.18078333469")
    check(J.lo>jlo*S and 2*ku/4<jhi,"monotone bound")
    cover(jhi,[(Q(1,4),Q(1),ku,Q(0))])
    left,right=Q("0.21202606173"),Q("0.21202606174")
    inside(A*I(iv(jlo).lo,iv(jhi).hi)/128,left**4,right**4)
    print("monotone J",I(iv(jlo).lo,iv(jhi).hi).show(11),"K4 in",I(iv(left).lo,iv(right).hi).show(11))

if __name__=="__main__":
    A=band()
    cube(A)
    quartic(A)
    monotone(A)
    print("PASS")
