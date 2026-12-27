from fractions import Fraction as F
from math import comb, factorial
from functools import lru_cache

def atan(q,n):
    return sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(n))

p=F(3141592653589793238462643383279,10**30)
assert p < 16*atan(5,32)-4*atan(239,33)
assert 16*atan(5,33)-4*atan(239,32) < p+F(1,10**30)
assert F(7**67,factorial(67)) < F(1,10**32)

@lru_cache(None)
def sine(h):
    a=2*p*h/7
    assert 0<=a<7
    return sum((-1)**j*a**(2*j+1)/factorial(2*j+1) for j in range(33))

@lru_cache(None)
def coef(m):
    if not m: return F(1,7)
    return 2*(sine(m%7)-sine((2*m)%7)+sine((3*m)%7))/(m*p)

b=[(-1)**j+F(-1,2)**j*sum(comb(j,h)*coef(abs(i+2*h-j))
     for h in range(j+1) for i in range(-3,4)) for j in range(4)]
c=[F(i,29) for i in (29,-16,20,-16)]
def matrix(e,s):
    u=[ci-e*bi for ci,bi in zip(c,b)]
    return [u[j]+s*u[j+1] for j in range(3)]

L=F(30246621927409798768,10**20)
U=L+F(1,10**20)
for s in (-1,1):
    a,h,d=matrix(L,s)
    assert a>F(1,100) and a*d-h*h>F(1,10**22)
    assert max(abs(a),abs(h),abs(d))<3
a,h,d=matrix(U,-1)
assert max(abs(a),abs(h),abs(d))<3 and a*d-h*h < -F(1,10**22)
print('PASS',L,U)
