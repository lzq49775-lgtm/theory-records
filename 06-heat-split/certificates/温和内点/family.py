"""Closed-form high-precision cross-check of the three LMTD constructions.
Uses mpmath, not an interval proof. No per-unit loops on the long blocks.
Independent of verify.py / constants.py, including the effectiveness formula.
"""
import mpmath as mp
mp.mp.dps=100
Z=mp.mpf(0)
one=mp.mpf(1)
exp=mp.exp
eta=lambda a: -mp.expm1(-a)
M=lambda a:1-(1+a)*exp(-a)
delta=mp.log(2)/2
f=eta(delta)
A=f*(1+2*delta)/delta

def require(ok):
    if not ok:raise ArithmeticError("cross-check failed")

def r(s,k):
    if s==1:return k/(1+k)
    e=mp.expm1(k*(1/s-1))
    return e/(1-s+e)

def nominal(n,k,a,w,state=(Z,Z,Z)):
    """Exact geometric sums for a block with H_i=a+iw, i=1,...,n."""
    T,b,C=state
    v=r(one,k)
    q=1-v
    base=a-q*w/v
    B=T-base
    tip=base+n*w+B*q**n
    avg=n*base+n*n*w/2+B*(1+q)*(1-q**n)/(2*v)
    E=v*w/(1+v)
    D=v*(base-w/2+E)/(1+v)
    J=v*B*(1+q)/2
    last=D+E*n+J*q**n+(b-D-J)*(-v)**n
    return tip,last,C+v*(avg+last-b)/(1+v)

def temp(s,blocks):
    T=Z
    for n,k,a,w in blocks:
        v=r(s,k)
        base=a-(1-v)*w/v
        T=base+n*w+(T-base)*(1-v)**n
    return T

def marginal(s,blocks):
    return mp.diff(lambda u:u*temp(u,blocks),s)

def test_blocks():
    # Compare the closed sums and numerical derivative to explicit stage loops.
    blocks=[(19,one/7,one*11,one/3),(7,one/4,one*29,one/8)]
    t=b=C=Z
    state=(Z,Z,Z)
    s=one*3/5
    m=y=Z
    for n,k,a,w in blocks:
        state=nominal(n,k,a,w,state)
        for i in range(1,n+1):
            h=a+i*w
            x=t+r(one,k)*(h-t)
            b=r(one,k)*((x+t)/2-b)
            t=x
            C+=b
            v=r(s,k)
            fp=mp.diff(lambda u:u*r(u,k),s)
            m=(1-v)*m+v*y+fp*(h-y)
            y+=v*(h-y)
    require(max(abs(x-y) for x,y in zip(state,[t,b,C]))<mp.mpf('1e-85'))
    require(abs(temp(s,blocks)-y)+abs(marginal(s,blocks)-m)<mp.mpf('1e-85'))

def trial(index,kind):
    H=one*10**index
    w0=H**(-one/4)
    tail=[]
    if kind=="any":
        a=mp.findroot(lambda x:exp(x)-1-3*x,2)
        t=one/3
        beta=(2*A*t*(1-t)**2/a)**(one/3)
        scale=H**(one/3)
        d0=beta*scale
        goal=eta(a)*beta/3
    else:
        if kind=="mono":
            a=mp.findroot(lambda x:4/mp.expm1(x)-1/x-x/(mp.expm1(x)-x),.92)
            p=mp.findroot(lambda x:exp(x)-1-x-x*x,1.79)
            fraction=M(a)/M(p)
            tail=[(p,fraction)]
            B=p*fraction
        else:
            a=mp.mpf('0.9087862529591')
            l,p=mp.findroot(lambda l,p:((exp(l)-1)/(1+l)-p/(exp(p)-1),eta(p)-p*exp(-p-l)-M(a)),(.95,.41))
            tail=[(p,one),(l,None)]
            B=p+l*eta(p)
        alpha=(a/(2*A*B**3))**(one/4)
        beta=1/(alpha*B)
        scale=H**(one/4)
        t=alpha/scale
        d0=beta*scale
        goal=eta(a)*beta/4
    ell=int(mp.nint(a*d0/f))
    R=[(ell,delta,H-2*ell,one*2)]
    Y,_,C=nominal(*R[0])
    require(H>2*ell and 2*(1-f)>1)
    n=int(mp.ceil(mp.sqrt(2*C/t)/w0))

    def donor(w):
        k=t*mp.log1p((1-t)*w)/(1-t)
        require(k*(1/t-1)<delta and 1+n*w<H)
        D=[(n,k,one,w)]
        stat=nominal(*D[0])
        low=n*w
        for length,level in tail:
            count=int(mp.ceil(length/delta))
            k=length*t/count
            require(k*(1/t-1)<delta)
            v=r(t,k)
            for _ in range(count):
                h=H*level if level is not None else low+1/(1-v)
                require(h<=H and (h-low)*(1-v)>=1-mp.mpf('1e-40'))
                low+=v*(h-low)
                D.append((1,k,h,Z))
                stat=nominal(*D[-1],stat)
        return D,stat[0],stat[2]/C-1
    eq=lambda v:donor(v*w0)[2]
    require(eq(one/2)<0<eq(2*one))
    w=w0*mp.findroot(eq,(one,one*11/10))
    D,X,err=donor(w)
    require(abs(err)<mp.mpf("1e-50"))
    if kind=="any":
        d=d0
    else:
        e=lambda b:(marginal(one+b*d0,R)-marginal(t,D))/H
        d=d0*mp.findroot(e,(one,one*9/10))
        require(d>0 and abs(e(d/d0))<mp.mpf('1e-50'))
    x=(1-t)/d
    G=(t*temp(t,D)+x*(1+d)*temp(1+d,R))/(X+x*Y)-1
    require(G>0)
    print(kind,"H=1e"+str(index),"gain/scale",mp.nstr(G/scale,15),"target",mp.nstr(goal,15),
          "d/d0",mp.nstr(d/d0,12))
    return abs(G/scale-goal)
if __name__=="__main__":
    test_blocks()
    for mode in ["any","interior","mono"]:
        errors=[trial(i,mode) for i in [4,8,16,24,40]]
        require(errors[-1]<mp.mpf("1e-8"))
    print("PASS. High precision only. See constants.py for rigorous enclosures.")
