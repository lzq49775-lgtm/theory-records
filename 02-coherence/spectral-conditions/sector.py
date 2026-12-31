"""Bounds for the spectral sum and for individual coherence."""
from flint import arb as A,ctx
from fractions import Fraction as F
ctx.prec=192
def need(b):
    if not b:raise ArithmeticError
def support(b,x):
    f=x.atanh()
    l=2*x/(b*(1-x*x)).sqrt()
    return 4*f/l,2*(x/(1-x*x)-f)/l**2
def run():
    T=A(139)/10
    U,V=support(8,A(31)/50)
    pi=A.pi()
    for n in range(3,12):
        rem=n*U**2
        for j in range(1,n):
            t=j*pi/n
            rem-=(T*t.cos()-2*V*t.sin()).max(A(0))**2
        need(rem>1)
        print('length',n,'strict square surplus',rem.str(12))
    b=44
    U,V=support(b,A(69)/100)
    need(11*F(7,4)+F(44)*4/7<45)
    start=pi/11;stop=pi/2
    for k in range(256):
        a=start+(stop-start)*k/256
        c=start+(stop-start)*(k+1)/256
        h=a.union(c)
        need(U*(pi/h).sqrt()+2*V*h.sin()>45*h.cos())
    print('PASS angular price 45, beta 44, forcing rho < 7/4')
    need(min((F('13.9')*y-8)/y**2 for y in (F(1),F(7,4)))+F('5.9')>11)
    print('PASS two cheap modes impossible, including algebraic repetitions')
if __name__=='__main__':run()