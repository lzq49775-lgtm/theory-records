"""High-precision illustration only. Closed forms avoid O(n) loops."""
from mpmath import mp as m
m.dps=75
def power_sum(x,n):
    return x*(1-x**n)/(1-x)
def original(n,k):
    r=k/(1+k)
    b=1-r
    M=r/(1+r)
    beta=-r*(1+b)/2
    gamma=-M-beta
    return M*n+beta*power_sum(b,n)+gamma*power_sum(-r,n)
def unit(k,s,n,mode):
    z=k*(1/s-1)
    if mode=="A":
        r=2/(1+s*(1+2/k))
        Fp=r*r/2
    else:
        u=-m.expm1(-z)
        L=z/u if z else 1
        r=1/(s*(1+L/k))
        Fp=r*r*((u-z*m.exp(-z))/(u*u) if z else m.mpf('.5'))
    b=1-r
    return 1-b**n,1-b**n+n*b**(n-1)*(Fp-r)
def optimum(N,k,mode):
    n=N**3
    x=m.mpf(1)/N**2
    H=original(n,k)/original(N,k)
    def deriv(a):
        return unit(k,1-a,n,mode)[1]-H*unit(k,1+a/x,N,mode)[1]
    def R(a):
        return (1-a)*unit(k,1-a,n,mode)[0]+(x+a)*H*unit(k,1+a/x,N,mode)[0]
    lo,hi=m.mpf(0),m.mpf('.5')
    assert deriv(lo)<0<deriv(hi)
    for j in range(159):
        mid=(lo+hi)/2
        if deriv(mid)<0:lo=mid
        else:hi=mid
    alpha=(lo+hi)/2
    f=2*k/(2+k) if mode=="A" else -m.expm1(-k)
    return [alpha,f/m.sqrt(2),R(0),(R(alpha)/R(0)-1)/N,f/2]

if __name__=="__main__":
    if not __debug__:raise RuntimeError("use normal Python")
    for k in [m.mpf('.25'),m.mpf('.02'),m.mpf('.001')]:
        for n in range(1,54):
            a=t=total=0
            r=k/(1+k)
            for i in range(n):
                y=t+r*(1-t)
                a=r*((y+t)/2-a)
                t=y
                total+=a
            assert abs(total-original(n,k))<m.mpf('1e-64')
            for s in [m.mpf('.9'),m.mpf('1.25')]:
                for mode in "AL":
                    ref=m.diff(lambda u:u*unit(k,u,n,mode)[0],s)
                    assert abs(ref-unit(k,s,n,mode)[1])<m.mpf('1e-64')
        print("k =",k,"  A: AMTD    L: LMTD")
        print("N,model,shift,limit of shift,R0,G/N,limit of G/N")
        for N in (10**4,10**5,10**7,10**9):
            for mode in "AL":
                record=optimum(N,k,mode)
                print(N,mode,*[m.nstr(y,14) for y in record],sep=",")
    print("PASS. 159 half-score recurrences and 636 marginal checks. Large N is illustrative.")
