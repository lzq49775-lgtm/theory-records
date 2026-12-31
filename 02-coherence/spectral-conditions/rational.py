"""Independent exact audit of the spectral constants and edge algebra. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import factorial

def check(ok):
    if not ok:
        raise ArithmeticError("rational check failed")

def atan(x, n):
    return sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(n))

# Machin's identity with alternating upper and lower bounds.
pi0=F(31415926,10**7)
check(pi0<16*atan(F(1,5),8)-4*atan(F(1,239),3))

def trig(t):
    # On [0,pi/2], evaluate a lower bound on sin(pi t) and an upper on cos(pi t).
    check(0<t<=F(1,2))
    x=t*pi0
    s=sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(6))
    c=sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(7))
    check(s>0)
    return s,c

def parabola(b,x):
    # Lower bounds on U^2 and W.  The remainder uses a geometric series.
    m=18
    a=sum(x**(2*k+1)/(2*k+1) for k in range(m))
    z=a+x**(2*m+1)/((2*m+1)*(1-x*x))
    l2=4*x*x/(b*(1-x*x))
    W=2*(x/(1-x*x)-z)/l2
    check(W>0)
    return 16*a*a/l2,W

def spectrum():
    U2,W=parabola(8,F(31,50))
    for n in range(3,12):
        cost=0
        for k in range(1,(n+1)//2): # k>=n/2 gives zero positive part
            s,c=trig(F(k,n))
            cost+=max(0,F(139,10)*c-2*W*s)**2
        check(n*U2-cost>1)
    U2,W=parabola(44,F(69,100))
    pieces=512
    for k in range(pieces):
        t=F(1,11)+F(9*k,22*pieces)
        hi=t+F(9,22*pieces)
        s,c=trig(t)
        check(U2>hi*max(0,45*c-2*W*s)**2)
    y=F(7,4)
    check(11*y*y+44<45*y)
    # Concave quadratic in y after multiplication by 10y^2.
    check(all(-51*z*z+139*z-80>0 for z in (1,y)))
    check(110-(139-80)==51 and 80+51==131)
    print("PASS exact Taylor bounds for lengths 3..11 and 512 coherence intervals")

def polynomials():
    # Degree at most six in each of a,b,c,d.  Values on a 7^4 grid determine
    # every coefficient. The last identity is multiplied through by 11^2.
    for a,b,c,d in product(range(-3,4),repeat=4):
        u=a*a+b*b
        v=c*c+d*d
        r=a*c+b*d
        area=a*d-b*c
        E=(a-c)**2+(b-d)**2
        check(4*area**2==2*(u+v)*E-E**2-(u-v)**2)
        check(E**2+4*area**2==4*(u*(u-r)+v*(v-r))-3*(u-v)**2)
        U=11*u-1
        V=11*v-1
        check((U*a-V*c)**2+(U*b-V*d)**2==U*V*E+11*(11*(u+v)-1)*(u-v)**2)
    print("PASS exact edge identities by polynomial interpolation (degree <= 6)")

def scalars():
    m=F(1,11)
    d=F(13,12000)
    check(F(9,10)-d/F(33,200)==F(1769,1980))
    check(F(10,11)<F('.96')**2 and F(1,2)<F('.71')**2)
    check(4*F('1.02')**2*(F(1,9)-m)-(F('.96')-F(2,3)*F('1.02'))**2==F(39,6875))
    a=F('.1')-(F('.71')+F(2,3)*F('1.02'))/20
    b=F(2,9)/20
    check(a==F(61,2000) and b==F(1,90))
    check(4*a*d-b*b==F(1411,162000000))
    check(F(144,121)/(1+F(144,121))<=F(5,8))
    check(F(2,15)**2<4*F(1,8)*F(2,21))
    check(F(4,3)-F(13,30)==F('.9'))
    check(F(13,10)/1200==d and 36*F('1.3')==F('46.8'))
    print("PASS Schur departure > 1/20, tangent constants and moment rescaling")

def directed_control():
    # On the unit-rate oriented square, G vanishes for the supported arc
    # and is nonpositive on all others. The symmetric perturbation at a
    # bidirected square, with rates 3 and 1, can have positive derivative.
    dots=(1,0,-1,0)
    areas=(0,1,0,-1)
    def gain(rho,step):
        return (rho*(dots[step]-1)+areas[step])/4
    check([gain(F(1),j) for j in range(4)]==[0,0,-F(1,2),-F(1,2)])
    check(-gain(F(1,2),1)-gain(F(1,2),3)==F(1,4))
    # Q^2=9 S^2 + S^(-2) -24 S -8 S^(-1) +22 I on the latter network.
    check(4*(10*gain(F(1,2),2)-24*gain(F(1,2),1)-8*gain(F(1,2),3))==-10)
    print("PASS directional controls on the directed and bidirected squares")

if __name__=="__main__":
    directed_control()
    spectrum()
    polynomials()
    scalars()
