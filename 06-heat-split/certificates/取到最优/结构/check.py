"""Exact checks for the AMTD attained-optimum notes. Python >=3.10, no packages."""
from fractions import Fraction as F
from math import isqrt
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

def enclosure(lo, hi, digits=14):
    assert lo <= hi
    d = 10**digits
    def decimal(k):
        return f"{k//d}.{k%d:0{digits}d}"
    return "["+decimal((lo*d)//1)+", "+decimal(-((-hi*d)//1))+"]"

def sqrt_bounds(x, bits=190):
    assert x >= 0
    d = 2**bits
    k = isqrt(int(x*d*d))
    assert F(k,d)**2 <= x < F(k+1,d)**2
    return F(k,d), F(k+1,d)

def exp_bounds(x, deg=45):
    assert 0 <= x <= 1
    # The omitted positive Taylor series is dominated by a geometric series.
    term = total = F(1)
    for k in range(1,deg+1):
        term *= x/k
        total += term
    return total, total+term*x/(deg+1)/(1-x/(deg+2))

def constant():
    rl,rh = sqrt_bounds(F(2))
    al,ah = 3/rh,3/rl
    bl,bh = 1+rl,1+rh
    # The sign is that of a*(1+2z-exp(z))-2*b*sqrt(z)*(z-1+exp(-z)).
    lo,hi = F(7,10),F(8,10)
    for _ in range(95):
        z = (lo+hi)/2
        el,eh = exp_bounds(z)
        sl,sh = sqrt_bounds(z)
        assert 1+2*z>eh and z-1+1/eh>0
        left = al*(1+2*z-eh)-2*bh*sh*(z-1+1/el)
        right = ah*(1+2*z-el)-2*bl*sl*(z-1+1/eh)
        if left>0:
            lo=z
        elif right<0:
            hi=z
        else:
            raise RuntimeError("increase precision")
    # Verify the final bracket flanks directly.
    el,eh = exp_bounds(lo)[0],exp_bounds(hi)[1]
    sl,sh = sqrt_bounds(lo)[0],sqrt_bounds(hi)[1]
    assert al*(1+2*lo-exp_bounds(lo)[1])-2*bh*sqrt_bounds(lo)[1]*(lo-1+1/el)>0
    assert ah*(1+2*hi-exp_bounds(hi)[0])-2*bl*sqrt_bounds(hi)[0]*(hi-1+1/eh)<0
    # Both 1-exp(-z) and 1-(1+z)exp(-z) increase.
    low = (1-1/el)/(ah*sh+bh*(1-(1+hi)/eh))
    high = (1-1/eh)/(al*sl+bl*(1-(1+lo)/el))
    print("z*", enclosure(lo,hi,22))
    print("c_cap",enclosure(low,high,22))

def block(n,t):
    """All inlets equal 1, all u=t. Exact high outlet and half score."""
    q=(1-t)/(1+t)
    r=1-q
    p=n*r/(1+r)-q*(1+q)*(1-q**n)/2-q*r**3*(1-(-r)**n)/(2*(1+r)**2)
    T=f=total=F(0)
    for _ in range(n):
        new=T+r*(1-T)
        f=r*((new+T)/2-f)
        T=new
        total+=f
    assert T==1-q**n and p==total
    return T,p

def donor(T,L,t,p,mu):
    return T/((1-t)*p),(T-t*L)/((1-t)*p),mu/p

def witness():
    n,m,t,s=512,8,F(21,1000),F(91,100)
    T,p=block(n,F(1,3))
    C0,g0,l0=donor(T,F(1),F(1,3),p,F(1))
    T,p=block(n-2,t)
    q=F(7,10)
    A=1/(t*(1+2*q))
    # Weak penultimate with low rise A. Its half-score tends to zero.
    T+=t*A
    r=2*t*q/(1+t*q)
    before=T
    T+=r*(1+A-T)
    p+=r*(T+before)/2
    C1,g1,l1=donor(T,1+A,t,p,1+A*2*q/(1+q))
    C=(1-s)/(s*m)
    g=2*(1-s**m)/m
    lam=2*(1-(1+m*(1-s))*s**m)/m
    # Recompute receiver using nominal strong tail and exact endpoint recurrence.
    out=(1-s)/(1+s)
    marginal=F(0)
    for _ in range(m):
        new=out+(1-s)*(1-out)
        marginal=s*marginal+(1-s)*(out+new)/2
        out=new
    assert 2*marginal/m==lam
    assert ((1+s)*out-(1-s))/(s*m)==g
    assert 0<l0<lam<l1<1
    w=(lam-l0)/(l1-l0)
    assert 0<w<1 and (1-w)*l0+w*l1==lam
    bound=(g-(1-w)*g0-w*g1)/(C+(1-w)*C0+w*C1)
    rl,rh=sqrt_bounds(F(2))
    kl,kh=3-2*rh,3-2*rl
    uppercube=(1-F(2,n))**3*F(32,27)*(kh*n+F(1,2)+1/(8*kl*n))
    assert uppercube < F(47,10)**3 and bound>F(479,100)
    print(f"n={n} m={m} t1={t} sR={s}")
    for key,value in (("lambda0",l0),("lambdaR",lam),("lambda1",l1),
                      ("omega",w),("cap lower witness",bound)):
        print(key,enclosure(value,value))
    print("exact comparison: U_loc < 4.70 < 4.79 < U_cap")

def check_contact():
    count=0
    for n,q in product(range(3,33),[F(i,17) for i in range(1,17)]):
        R=1-q
        # Differentiate nominal score directly with respect to q.
        T=f=p=Tf=ff=pf=F(0)
        for _ in range(n):
            new=T+R*(1-T)
            newf=q*Tf-(1-T)
            ff=-((new+T)/2-f)+R*((newf+Tf)/2-ff)
            f=R*((new+T)/2-f)
            T,Tf=new,newf
            p+=f
            pf+=ff
        alpha=(1+q)/2
        h=1-alpha*q**(n-1)
        hp=-q**(n-1)/2-alpha*(n-1)*q**(n-2)
        a0=q**n/(1-q**n)
        assert h+a0*(h+(1-q)/(2*q))==1
        assert -(hp+a0*(hp-1/(2*q*q)))==alpha*n*q**(n-2)/(1-q**n)<-pf/p
        count+=1
    print("contact derivative checks",count)

def receiver(r,s,nu):
    """Compute h and mu independently using the thermal recurrence, and via E,D."""
    E=F(1)
    D=p=b=F(0)
    low_to_high=(1-s)/(1+s)
    k=s/(1+s)
    for i,ri in enumerate(r):
        y=1-ri
        X=(y+s)/(1+s*y)
        if i==0:
            E*=(1+X)/2
            D+=k*(1-X)
            b=ri/2
            # Initial hot inlet is 1/ri in the unit-rise representation.
            T=low_to_high+(1-low_to_high)*(1-X)/2
            mu=(1-X)*T/2
        else:
            E*=X
            D+=k*(1/X-X)
            b=ri*(1-b)
            new=T+(1-X)*(1-T)
            mu=X*mu+(1-X)*(T+new)/2
            T=new
        p+=b
    h=(T-low_to_high)/(1-low_to_high)
    assert h==1-E and mu==1-(1+D)*E
    return h-nu*mu,p,E,D

def check_chord():
    count=0
    for s,nu in product([F(i,7) for i in range(1,7)],[F(0),F(1,3),F(1),F(4)]):
        for r in product([F(0),F(1,3),F(1)],repeat=4):
            F0,p,E,D=receiver(r,s,nu)
            for i,u in enumerate(r):
                if not 0<u<1:
                    continue
                f0,p0,*_=receiver(r[:i]+(F(0),)+r[i+1:],s,nu)
                f1,p1,*_=receiver(r[:i]+(F(1),)+r[i+1:],s,nu)
                assert p==(1-u)*p0+u*p1
                ell=F(1,2) if i==0 else F(1)
                X=(1-u+s)/(1+s*(1-u))
                Ti=1-ell+ell*X
                k=s/(1+s)
                Di=k*ell*(1-X**2)/Ti
                delta=s*(1-X)*(X-s)/(1-s*X)
                actual=F0-(1-u)*f0-u*f1
                predicted=E/Ti*ell*delta*(nu*(1+D-Di)-1-nu*k*(1+s-1/s+X))
                assert actual==predicted
                if 1>nu*(1+D-s+(1-s)/(1+s)):
                    assert actual<0
                count+=1
    print("exact chord and unit-rise recurrence checks",count)

if __name__=="__main__":
    constant()
    witness()
    check_contact()
    check_chord()
    print("PASS. Grid checks are independent diagnostics, not the analytic proof.")
