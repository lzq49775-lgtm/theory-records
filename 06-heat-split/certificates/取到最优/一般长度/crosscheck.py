"""Direct recurrence checks and trial values for the asymptotic formula.
Python 3.10+, exact rational checks and outward-rounded arithmetic only.
This does not decide the onset of the eventual structural theorem.
"""
from fractions import Fraction as F
from math import isqrt
from certify import I, interval, GRID, donor, mu
if not __debug__:
    raise RuntimeError("Use python without -O")

def atom(t,ratios):
    # One low-rate cold rise at the first stage. T is the nominal cold
    # temperature, m the actual marginal at low rate, including r=0, r=rho.
    T=m=p=f=0
    for i,r in enumerate(ratios):
        rlow=2*r/(2*t+(1-t)*r)
        if i==0:
            new=t+(1-t)*r/2
            m=rlow/2
        else:
            new=T+r*(1-T)
            m=m+rlow*(1-m)
        f=r*((T+new)/2-f)
        p+=f
        T=new
    return T,(T-t)/(1-t),p,m

def checks():
    count=0
    for t in map(F,("0.023","0.15","0.33","0.61","0.8")):
        q=(1-t)/(1+t)
        rho=1-q
        for a in map(F,("0.05","0.4","0.7071","0.9999")):
            r=2*t*a/(1+t*a)
            for k in (2,3,5,6,11,28):
                p,dp,h,dh=donor(k,q)
                # The original full-prefix score and its derivative.
                total=slope=last=der=F(0)
                T=dT=F(0)
                for _ in range(k):
                    new=T+rho*(1-T)
                    dnew=q*dT-(1-T)
                    A=(T+new)/2-last
                    der=rho*((dT+dnew)/2-der)-A
                    last=rho*A
                    total+=last
                    slope+=der
                    T,dT=new,dnew
                assert (total,slope)==(p,dp)
                assert h==(T-t)/(1-t)
                dt=F(-2)/(1+q)**2
                assert dh==((dT-dt)*(1-t)+(T-t)*dt)/(1-t)**2
                TA=1-q**k*(1-r)
                assert atom(t,[rho]*k+[F(0),r])==(
                    TA,(TA-t)/(1-t),p+r*(1-q**k*(1-r/2)),1)
                assert atom(t,[F(0),r])==(
                    t+(1-t)*r,r,r*(t+(1-t)*r/2),2*a/(1+a))
                count+=1
            for j in (2,4,8,10,22):
                s=a
                z=(1+s)/(1-s)
                T,m,p,b=1/z,F(0),F(0),F(0)
                for _ in range(j):
                    rz=2/(z+1)
                    m=(1-rz)*m+rz*T+rz**2*(1-T)/2
                    T+=rz*(1-T)
                    b=1-b
                    p+=b
                assert p==j//2 and (z*T-1)/(z-1)==1-s**j and m==mu(j,s)
                count+=1
    print("PASS.",count,"rational recurrence checks for donor, derivatives and receiver.")

def states(x,low,rises,D):
    # Equations (39), (40). Normalize the running sum of the rises to 1.
    T=m=f=p=total=F(0)
    for r,delta in zip(low,rises):
        total+=delta
        old=1-delta/total
        U=2*x/(2-(1-x)*r)
        high=r*U
        new=old*(T+high*(1-T))+(1-old)*U
        if D:
            m=old*((1-r)*m+r)+(1-old)*r/2
            f=high*((old*T+new)/2-old*f)
        else:
            m=(1-high)*old*m+high*(old*T+new)/2
            f=r*((old+1)/2-old*f)
        p=old*p+f
        T=new
    return T,m,f,p

def direct(x,low,rises,D):
    # Construct the hot inlets once at the lower rate. Re-evaluate both
    # endpoints from them. Differentiate the nominal score w.r.t. x on D.
    assert sum(rises)==1
    base=x if D else F(1)
    previous=F(0)
    devices=[]
    for l,delta in zip(low,rises):
        H=previous+delta/l
        devices.append((base*l/(2-l),H))
        previous+=delta

    def forward(rate):
        T=m=f=p=dT=df=dp=F(0)
        for u,H in devices:
            r=2*u/(rate+u)
            dr=2*(u/x)/(1+u)**2 if D and rate==1 else F(0)
            new=T+r*(H-T)
            dnew=(1-r)*dT+dr*(H-T)
            m=(1-r)*m+r*T+r**2*(H-T)/2
            A=(T+new)/2-f
            df=dr*A+r*((dT+dnew)/2-df)
            dp+=df
            f=r*A
            p+=f
            T,dT=new,dnew
        return T,m,f,p,dp

    Lo=forward(base)
    Hi=forward(base/x)
    assert Lo[0]==1
    if D:
        assert Hi[-1]>=Hi[3]*x*(1-x)**2/16
        return Hi[0],Lo[1],Hi[2],Hi[3]
    return Hi[0],Hi[1],Lo[2],Lo[3]

def verify_states():
    count=0
    for D in (True,False):
        for x in map(F,('0.001','0.135','0.5','0.9','0.999')):
            for k in range(1,11):
                low=[F((11*i+3*k)%16+1,17) for i in range(k)]
                for rise in ([1]+[0]*(k-1),
                             [7]+[0]*(k-2)+[4] if k>1 else [2],
                             list(range(1,k+1))):
                    rises=[F(u,sum(rise)) for u in rise]
                    assert states(x,low,rises,D)==direct(x,low,rises,D)
                    count+=1
    print("PASS.",count,"exact hot-inlet vs four-state checks, including donor slope (41).")

def sqrtI(x):
    return I(isqrt(x.a*GRID),isqrt(x.b*GRID)+1)

def cubeI(x):
    l,r=0,GRID
    while l+1<r:
        u=(l+r)//2
        if u**3<=x.a*GRID**2:l=u
        else:r=u
    assert l**3<=x.a*GRID**2<=x.b*GRID**2<(l+100)**3
    return I(l,l+100)

a=sqrtI(interval(F(1,2)))
kappa=3-4*a
ell=cubeI(32*kappa/27)
A=4-1/(2*kappa)
B=15*ell**2/16
tau=sqrtI(B/A)
C=2*ell*sqrtI(A*B)/3

def trial(n,j,t,d,a=a,alpha=F(1,2)):
    # Fixed t, a, alpha. Match lambda exactly via an interval for s.
    q=(1-t)/(1+t)
    r=2*t*a/(1+t*a)
    k=d-2
    TA=1-q**k*(1-r)
    TB=t+(1-t)*r
    PA=donor(k,q)[0]+r*(1-q**k*(1-r/2))
    PB=r*(t+(1-t)*r/2)
    P=alpha*(PA/TA)+(1-alpha)*(PB/TB)
    lam=(alpha/TA+(1-alpha)*2*a/(1+a)/TB)/P
    GD=(alpha*(TA-t)/(1-t)/TA+(1-alpha)*r/TB)/P
    CD=1/(1-t)/P
    D=10**48
    l,u=0,D
    def test(x):
        return 2*mu(j,interval(F(x,D)))-j*lam
    while l+1<u:
        v=(l+u)//2
        sign=test(v)
        if sign.a>0:l=v
        elif sign.b<0:u=v
        else:raise ArithmeticError("Increase the internal interval precision")
    assert 0<l<u<D and test(l).a>0>test(u).b
    s=I(l*(GRID//D),u*(GRID//D))
    return (2*(1-s**j)/j-GD)/(CD+(1-s)/(s*j))

def rounded(x):
    a,b=((k*10**7+GRID//2)//GRID for k in (x.a,x.b))
    assert 0<a==b
    return f"{a//10**7}.{a%10**7:07d}"

def scales():
    print("n              even j        (ell*n^(1/3)-G_I)/n^(1/6)  (G_I-G_T)*n^(1/3)")
    for power in range(1,6):
        u=10**power
        n=u**6
        j0=3*ell*(u*u)/2
        j=2*((j0.a+GRID)//(2*GRID))
        assert j%2==0 and (j-1)*GRID<j0.a<j0.b<(j+1)*GRID
        GI=trial(n,j,tau/u,n)
        GT=trial(n,j,tau/u,n-j-1)
        first=(ell*(u*u)-GI)/u
        gap=(GI-GT)*(u*u)
        print(f"10^{6*power:<8d} {j:12d}             {rounded(first)}                {rounded(gap)}")
    print("Predicted trial limits:              ",rounded(C),"              ",rounded(ell**2/2))
    print("Trial pairs only. These are not certified maxima.")

def constant_term():
    # First-order shift of a, alpha, and v. No optimization is run.
    da=tau*(1+2*a)/2
    dalpha=tau*(F(11,8)+a/2)
    dv=-9*C/10
    D=(8113-15562*a)/6885
    print("n              even j        G_trial - ell*n^(1/3) + C*n^(1/6)")
    for power in range(1,7):
        u=10**power
        n=u**6
        j0=3*ell*(u*u)/2+dv*u
        j=2*((j0.a+GRID)//(2*GRID))
        assert j%2==0 and (j-1)*GRID<j0.a<j0.b<(j+1)*GRID
        value=trial(n,j,tau/u,n,a+da/u,F(1,2)+dalpha/u)
        error=value-ell*(u*u)+C*u
        print(f"10^{6*power:<8d} {j:12d}            -{rounded(-error)}")
    print("Predicted trial limit:              -"+rounded(-D))
    print("Trial pairs only. These are not certified maxima.")

if __name__=="__main__":
    checks()
    verify_states()
    scales()
    constant_term()
