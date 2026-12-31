"""Rational part of the tilted Schur test. All inequalities checked exactly."""
from fractions import Fraction as F
from math import factorial
def check(x):
    if not x:raise ArithmeticError
u=F(7,2); h=1+u/10; gamma=F(999,1000)
limit=F(141,100)
def universal():
    check((2*u/(u+1))**2<3*F(899,1000)**2)
    check(gamma*u/(u+1)*F(66,100)**2>F(336,1000))
    check(1-limit/h**2>F(22,100))
    logh=sum((-1)**(i+1)*(h-1)**i/i for i in range(1,12))
    check(u*u/100+2*limit*((h-1)/h-logh)>0)
    check((u*F(66,100)-1)/(u*F(66,100)+1)<F(2,5))
    check((u*F(3,7)-1)/(u*F(3,7)+1)==F(1,5))
    check(sum(F(238,100)**k/factorial(k) for k in range(11))>10)
    check(F(22,100)*u*u*(1/u-F(1,10))**2>limit/24)
def floor_at(r):return F(336,1000)-F(18,100)*(r-F(5,4))
def verify():
    universal()
    for i in range(1250,1350):
        l=F(i,1000); r=l+F(1,1000)
        delta=F(2,3)*(8*r*r+F('12.2')-F('16.046')*r)
        def works(t):return 1/t+81/(10-t)>10+delta/gamma
        a,c=10000,90000
        while c>a+1:
            j=(a+c)//2
            if works(F(j,10000)):c=j
            else:a=j
        t=F(c,10000)
        check(1<t<10 and works(t))
        D=t*((10-t)/9)**9
        b=1+(floor_at(l)*(u+1)/(gamma*u)-F(1,10))*u*u/10
        check(0<floor_at(r)<=floor_at(l)<=F(336,1000))
        check(1<b<=limit and b**10<D*h**20/2)
        if i%10==0 or i==1349:print(l,r,'t',t,'floor',floor_at(l))
    print('PASS 100 closed intervals, tilted determinant, relative gap >=',gamma)
if __name__=='__main__':verify()