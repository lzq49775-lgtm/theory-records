"""Cross-check certified binary search against independent exhaustive evaluations."""
from ring import best,S,print_bounds
import mpmath as mp
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("Do not use -O")
mp.mp.dps=70
def contains(x,y):return x.lo<=S*y<=x.hi
theta={n:(mp.pi/n,mp.sin(mp.pi/n),mp.cos(mp.pi/n)) for n in range(3,1502)}
def exhaustive(q,cap=None):
    v=mp.mpf(q.numerator)/q.denominator
    vs=[]
    for n in range(3,(cap or 1500)+1):
        h,s,c=theta[n]
        if n==4 and v==1:continue
        x=v*s/c
        if x<1:
            vs.append((x*c*c/(n*mp.atanh(x)),n))
    return max(vs) if vs else None
cases=0
decay="0.7"
for rho in ("0.05","0.4","0.5","0.748261857371113345","0.748261857371113346","0.9","1","1.1","1.3","2","3.8","5","10","39","91"):
    for cap in (3,4,5,6,7,9,22,65,130,None):
        v=exhaustive(Q(rho),cap)
        try:d=best(rho,decay,cap)
        except ValueError:
            assert v is None
            cases+=1
            continue
        assert v and d["states"]==v[1] and contains(d["R"],v[0]),(rho,cap,v)
        if cap is None:assert 1/mp.mpf(1500)<v[0]
        n=d["states"]
        h,s,c=theta[n]
        x=mp.mpf(rho)*s/c
        rate=mp.mpf(decay)
        a,b=rate*(1+x)/(4*s*s),rate*(1-x)/(4*s*s)
        entropy=(a-b)*mp.log(a/b)
        for k,w in dict(forward=a,backward=b,sigma=entropy,normalized=n*entropy/rate,omega=Q(decay)*Q(rho)).items():
            assert contains(d[k],w),(rho,cap,k)
        cases+=1
    print("rho",rho,"states",n,"R",print_bounds(d["R"],19))
print("PASS",cases,"unrestricted or capped comparisons; 70-digit numerical cross-check")
