"""Compare the two independent profile parametrizations. Uses mpmath 1.3.
Numerical regression only.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'平衡渐近'))
from transition import Model, band, mp, P, Q, u_star
assert __debug__
mp.dps=85
one=mp.mpf(1)
eps=mp.mpf("1e-48")

def independent_u(a):
    # No Newton iteration or precomputed u_star in the equation solve.
    left=mp.mpf(0)
    right=mp.log1p(2*a)+2
    assert mp.expm1(right)-right>a
    for _ in range(240):
        mid=(left+right)/2
        if mp.expm1(mid)-mid<a:
            left=mid
        else:
            right=mid
    return (left+right)/2

def second(f,b,e,x2,x3):
    # P2 and P3 of the independent review, extended to a variable b,e.
    v2=min(x2,mp.sqrt(f*b/u_star))
    z=independent_u(f*b/v2**2)
    v3=min(x3,mp.root(f*f*b,3))
    r=f*f*b/(2*v3**3)
    s2=f*b*mp.exp(-z)/v2
    s3=f*b/v3*(e/(e-1+2*mp.sqrt(r*e)) if r>1/e else 1/(1+r))
    return s2,s3

def first(f,b,e,x2,x3):
    return (x2*P(f*b/x2**2)[0],
            mp.sqrt(2*b*x3)*Q(f*mp.sqrt(b/(2*x3**3)),e)[0])

def compare(f,b,e,x2,x3):
    a=first(f,b,e,x2,x3)
    b2=second(f,b,e,x2,x3)
    err=max(abs(u/v-1) for u,v in zip(a,b2))
    assert err<eps, (a,b2,err)
    return a,err

def main():
    worst=dg=di=mp.mpf(0)
    points=windows=0
    for law in ('LMTD','AMTD'):
        for c in (one+mp.mpf('1e-10'),one+mp.mpf('.01'),mp.mpf('1.25'),mp.sqrt(2)):
            f=1-1/c
            delta=band(law,c)
            ec=Model(law,c,delta).peak()[1]
            # Probe both sides of every switch as well as its exact formula.
            for b,e in [(one/2,ec),(one/4,Model(law,c,3*delta).peak()[1])]:
                for offset in [-mp.mpf('1e-27'),0,mp.mpf('1e-27')]:
                    x2=mp.sqrt(f*b/u_star)*(1+offset)
                    for x3 in [mp.root(f*f*b,3),mp.root(f*f*b*e/2,3)]:
                        _,err=compare(f,b,e,x2,x3*(1+offset))
                        worst=max(worst,err); windows+=1
            for D in map(mp.mpf,['0.01','0.3','1','3','10','100','10000','1e8','1e13']):
                k=delta*(1+1/D)
                b=D/(1+2*D)
                e=Model(law,c,k).peak()[1]
                assert ec/(1+1/D)-eps<=e<=ec+eps
                for n in [1,3,7,113,10**4,10**7,10**10,10**14]:
                    sq,cb=mp.sqrt(n),mp.root(n,3)
                    x2,x3=D/sq,D/cb**2
                    (g,i),err=compare(f,b,e,x2,x3)
                    (g0,i0),err0=compare(f,one/2,ec,x2,x3)
                    rg,ri=(g0-g)*sq,(i0-i)*cb
                    assert -eps<=rg<=one/8+eps
                    assert -eps<=ri<=3*mp.sqrt(D/2)/(4*D+3)+eps
                    assert ri<=mp.sqrt(one*3/32)+eps
                    worst=max(worst,err,err0)
                    dg=max(dg,rg);di=max(di,ri)
                    points+=1
    print("Precision",mp.dps,"digits")
    print("Fixed physical parameter checks",points,"switch checks",windows)
    print("Max relative difference for identical inputs",mp.nstr(worst,10))
    print("Largest observed upper bound differences, G I",mp.nstr(dg,12),mp.nstr(di,12))
    print("PASS. Sampled agreement only. See analytic proof for uniformity.")
if __name__=="__main__":
    main()
