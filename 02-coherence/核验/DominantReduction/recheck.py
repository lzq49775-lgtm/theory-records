"""Independent implementation of the most delicate continuous checks.
Python 3.10+, mpmath 1.3.0. No imports from the proof certificates."""
from fractions import Fraction as F
from math import isqrt
from mpmath import iv

iv.dps=32
I=iv.mpf
pi,sin,cos,sq=iv.pi,iv.sin,iv.cos,iv.sqrt
def ck(x,*a):
    if not x: raise ValueError(a)
def num(x): return I(x.numerator)/x.denominator

def G(h,b,a):
    # Direct evaluation of the closed cycle support, not its tangents.
    l=2*sin(h)*sq((h/pi)*a)
    y=l*sq(b)/2
    w=sq(1+y*y)
    return 4*(iv.log(y+w)+y*w)*sin(h)/l**2 # multiply by cos(h)
def angles(n,status):
    k=n
    j=17 if status==1 and n==7 else n
    if status>=0:
        b,q=19,I(1)
        target=[I("27.6"),I("27.84"),I("11.5")+19/I("1.15")][status]
    else:
        b=14
        N=-status
        m,T={3:(540,2400),4:(470,2400),5:(347,2363),6:(343,2307),
             7:(312,2328),8:(273,2380),9:(290,2400)}[N]
        q=1-(N-k)*(I(m)/1000)**2
        target=I(T)/100
    eta=pi/n
    de=sin(2*eta)*sin(eta)
    stack=[(0,1)]
    count=0
    while stack:
        a,c=stack.pop()
        ck(c-a>1e-12,n,status,a,c)
        h=eta+(pi/2-eta)*I([a,c])
        l,r=sin(h-eta),sin(2*eta-h)
        d=l*r/de
        if d.a<0:d=I([0,max(I(0),d.b)])
        v=target*cos(h)
        if G(h,b,q/(1+d))>v:
            count+=1
            continue
        if status>0 and j in (6,7,17):
            H,y,z={6:(548,193,193),7:(486,204,219),17:(469,160,170)}[j]
            if h<I(H)/1000 and G(h,b,1-(I(y)/1000)**2)>v:
                bad=1-((I(z)/1000)**2*(r*r-l*l)+l*l)/sin(h)**2
                if G(h,b,bad)>v:
                    count+=1
                    continue
        mid=(a+c)/2
        stack.extend([(a,mid),(mid,c)])
    return count

def rt(x,up=False):
    ck(x>=0)
    scale=10**15
    return F(isqrt((x.numerator*scale*scale)//x.denominator)+int(up),scale)
def check_cut(n,g,T,b,E,m0,P0,dynamic=None):
    T=F(T,100)
    E=F(E,1000)
    k=F(n*(10-n),10)
    if g:
        a,p={100:(341,89),99:(336,86),90:(294,61),75:(228,31),70:(206,23)}[g]
        a,p=F(a,1000),F(p,1000)
    rho=F(115,100) if dynamic else F(1)
    loss=10*rho*rho+b-T*rho
    if dynamic:
        D,C,C2,A,A2,pad=dynamic
        q=rt(1-F(D,1000)**2)
    else:
        m=F(m0,10**9)
        P=F(P0,10**9)
    stack=[(F(0),F(1),F(0),E)]
    count=0
    while stack:
        x,X,y,Y=stack.pop()
        if dynamic:
            t=rt(E*E-y*y,True)
            m=rt(q*q/n)-min(C*E,C2*t)/1000
            P=min(A*E,A2*t)/100+F(211,10)*(2-2*q-y*y)+F(pad,1000)
        v=T*T*Y*Y/8
        ck(0<=v<min(b,T))
        # (b+v)^2 + (b-v)^2 X^2 increases with v.
        force=Y*rt((b+v)**2+((b-v)**2+4*T*T)*X*X,True)
        z=max(m,force/(2*b))
        entropy=sum(4*x**(2*j+2)/(2*j+1) for j in range(7))
        B=b*z*z-force*z+entropy-P*X
        rhs=loss-( (b if dynamic else T)-v)*y*y
        # Monotonicity of the cubic eliminates the unknown positive root.
        if B>0 and (rhs<=0 or (g and rhs*(1+(rhs*X/B)**2/(k*p))<k*a*B)):
            count+=1
            continue
        ck(X-x>F(1,10**10),n,g,x,X,y,Y)
        v,u=(x+X)/2,(y+Y)/2
        stack.extend([(x,v,y,u),(x,v,u,Y),(v,X,y,u),(v,X,u,Y)])
    return count

if __name__=="__main__":
    total=0
    for h in range(3):
        total+=sum(angles(j,h) for j in range(3,11))
    for N in range(3,10):
        total+=sum(angles(j,-N) for j in range(3,N+1))
    print("PASS direct support formulas",total,flush=True)
    total=0
    amp=[(3,0,2400,540,44991),(4,0,2400,470,37589),
         (5,70,2363,400,29832),(6,99,2307,400,15860),
         (7,99,2328,345,13841),(8,70,2380,300,18475),(9,0,2400,290,14560)]
    for n,g,T,m,P in amp:
        total+=check_cut(n,g,T,14,150,m*10**6,P*10**5)
    for n,T,A,pairs in [(5,2363,1170,[(100,70)]),(8,2380,777,[(80,70)]),
        (6,2307,846,[(65,99),(50,90),(15,75)]),(7,2328,814,[(65,99),(50,90),(15,75)])]:
        for d,g in pairs:
            m=isqrt(10**18//n)-d*10**6
            P=A*d*10**4+T*d*d*10
            total+=check_cut(n,g,T,14,180,m,P)
    print("PASS rational cuts",total,flush=True)
    n6=check_cut(6,100,2760,19,193,0,0,(193,657,730,647,1000,0))
    n7=check_cut(7,100,2784,19,204,0,0,(219,637,712,591,878,136))
    n17=check_cut(7,100,2760,19,160,0,0,(170,637,712,579,900,0))
    print("PASS rational high-coherence cuts",n6,n7,n17)
