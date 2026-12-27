"""Standard-library diagnostics of critical-point efficiency. Not interval bounds."""
from math import exp, expm1, sqrt, log1p, e


def N(x):
    if not x:
        return 1.
    if x > 0:
        return x*exp(-x)/(-expm1(-x))
    return x/expm1(x)


def marginal(x):
    if abs(x)<.001:
        return .5+x*(1/6-x*x/180)
    if x>0:
        return 1-marginal(-x)
    return exp(x)*(expm1(x)-x)/expm1(x)**2


def root(a,b,fun):
    assert fun(a)<0<fun(b)
    for _ in range(65):
        y=(a+b)/2
        if fun(y)<0:
            a=y
        else:
            b=y
    return (a+b)/2


def test(r,ell):
    a=1-r
    m=exp(-ell)
    d=-log1p(-m)
    p=m*m*marginal(d)
    def s(t):
        return sqrt(p/marginal(-t))
    def eff(t):
        u=s(t)
        h=t+u*N(-t)/(1-u)
        eta=root(-2*r/a-1,h+1,lambda v:v+r/a*N(-v)-h)
        return u*(N(eta)-N(t))/(N(eta)+t)
    hi=root(0,2*ell+16,lambda t:s(t)-r)
    grid=max(eff(hi*i/2000) for i in range(2001))
    if r<=.5:
        expected=(1-r/(-log1p(-r)))*m
        value=eff(0)
    else:
        y=(1-2*a)/a
        expected=a/2*(y/e)**(1-2*a)*m**(2*a)*ell**(a-1)
        t=root(0,hi,lambda t:t*s(t)-y)
        value=eff(t)
    print(f"{r:4.2f} {ell:4d} {value/expected:14.9f} {grid/expected:14.9f}")
    if ell==250:
        assert abs(value/expected-1)<.025


if __name__=="__main__":
    print("Single branch on p=pU, compared with leading-scale predictions.")
    print("r<=.5: reference Phi(0)*m, trial t=0. r>.5: reference (A), trial ts=y*.")
    print("r   ell  trial/reference  grid/reference")
    for r in (.3,.5,.55,.7,.9):
        for ell in (30,100,250):
            test(r,ell)
    print("PASS (numerical diagnostics only)")
