# SPDX-License-Identifier: BSD-3-Clause
"""Rational arithmetic for the explicit perturbation radius in the research note.
The bounds on the pencil and all quantities at the root are proved by certify.py."""
from fractions import Fraction as F
from math import factorial
def ok(pred):
    if not pred: raise ArithmeticError('inequality failed')
def run():
    d=F(1,10**36)     # distance in (directed rates,frequency)
    dq=F(1,10**40)    # radius in directed rates alone
    t=F(1,10**11)     # three roots lie in this disk
    r=F(1,1000)       # Cauchy contour for the cubic multiplier
    a=F(1,10000)      # complex Taylor radius for the smooth functions
    ok(2**2*17<9**2)
    b=r+10*a
    ok(28*b<1 and 26*b/(1-28*b)<1)
    ok(26*9/(1-28*b)**2<300)
    # Coherence cannot jump to another branch within the rate ball.
    ok(17+9*dq<18 and 18*9*dq*36**17 < 7*F(1,10**6))
    ok(26*28*F(1,10**6)/(1-28*F(1,10**6))<1)
    ok(300<9*34 and 1+34**2<35**2 and 35*dq<d)
    # Remaining Taylor coefficients of the scalar complement, s^6 and up.
    drift=207*r+847*r*r+26*28**5*r**3/(1-28*r)
    ok(drift<1 and 300*d<43*t**3)
    eta=(1+t/r)**3-1
    eps=(300*d/r**3+46*eta)/(1-eta)
    ok(eps<3*F(1,10**6))
    err=[eps/r**k for k in range(3)]
    for i,(base,target) in enumerate([(F('.12'),F('.1')),(F('.96'),F('.9')),(F('1.9'),F('1.8'))]):
        ok(base-sum(v*u for v,u in zip(err,[F('.003'),F('.010'),F('.052')][i::-1]))>target)
    ok(46+208+851<2000)
    print('PASS explicit rate radius 1e-40, three-root disk 1e-11, cubic multiplier and signs')
    # Holomorphic extensions on the complex a-ball.
    ok(F('.0023')-a>F('.002') and 4+a<5)
    ok(sum(F(7)**i/factorial(i) for i in range(10))>500)
    ok(F(60*5*18,18)/(1-a)**2<10**4)
    ok(34*a**2<1 and 22*(1/r**2)**2<10**14 and 10**4+2/r**2<10**8)
    ok(10**7/a==10**11 and 10**8/a==10**12)
    ok(2*10**8/a**2==2*10**16)
    ok(1/(1-d/a)<2 and 2*10**7/a**2==2*10**15 and 2*10**8/a**3==2*10**20)
    ok(F('.00096')/(1+d)**2-4*10**12*d>F('.0009'))
    # J v, Hessian cross terms, and the third order remainder.
    ok(2000+2*10**11<3*10**11)
    ok(F(2,10000)+4*10**16+F(3,2)*10**22<2*10**22)
    ok(10**26+2*10**20<2*10**26)
    ok(F('.0009')-2*10**22*d>F('.0008') and F(1,10000)-2*10**26*d>F(1,20000))
    print('PASS uniform simultaneous edge estimate and quadratic growth >= distance^2/20000')
if __name__=='__main__':run()
