"""Strict separation for every n>=10**8. All comparisons use rationals."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use python without -O")

N=10**8
a=F(7,10)
beta=F(7,8)
s=F(1,8600)
p=F(1,1849)
E=400*s
assert N*E**6>1 and E<F(1,20) and 4*p==E**2

# One-rise upper bound, including the subtracted donor secant.
l,r=F('0.22871355'),F('0.22871356')
assert (12*l+3)**2<33<(12*r+3)**2
K=2*r*(1-l)**2/(1+3*l)
c=F('0.57617')
gap=F(2,5)
assert 32*(K+F(1,N))<27*c**3 and c-gap*E**2>F('.575')
target=27*F('.575')**3/32
assert target>max(F(100,N),F(294,1900)+F(1,N),
                  (K+F(1,N))*27*F('.7')/(4*F('1.7')**3))
assert F('.7')*F('.99')/F('1.7')>gap

def b(e):
    return 4*a*(1+a*e/2)/((1+a)*(1+(2-e/2)*a))

def check(l,h,v,V):
    # l <= n^(-1/6) <= h and v <= j*n^(-1/3) <= V
    A=(1-(V+3*h*h)*h**4)/(1+3*h/2)-2*h**5
    x=(v-h*h)*beta*l
    X=(V-l*l)*beta*h
    lo=(v+l*l)*beta**2*(1-2*X/3)
    hi=(V+h*h)*beta**2*(1-2*x/3+X*X/4)
    assert 0<=x<X<1 and lo*A>2*h and hi*h**6<b(l) and 2*h<b(l)
    assert b(l)*A>2*h**7
    D=((1-l/b(h))/A+hi/b(l))/((1-h/2)*(1-2*h**7/(b(l)*A)))
    R=beta/(v*(1-beta*h**3))
    return (2*beta*(1-X/2)-h**2*D)/(D+R)+gap*l*l

lower=min(check(i*s,(i+1)*s,beta+j*p,beta+(j+1)*p)
          for i in range(400) for j in range(-4,4))
assert lower>F('0.57624')
print('Every integer n >=',N,'both budgets, 3200 rational rectangles.')
print('Two-rise D witness > 0.57624 n^(1/3) - 0.4')
print('Every single-rise D < 0.57617 n^(1/3) - 0.4')
print('PASS. No estimate of the first transition.')
