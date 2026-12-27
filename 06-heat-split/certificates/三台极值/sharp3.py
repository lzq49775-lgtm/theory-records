"""Exact AMTD recovery supremum for at most three stages per train.
Python 3.10+ standard library. All checks, including device examples, use
fractions. The text supplies the reduction to the two certified polynomials.
"""
from fractions import Fraction as F
from itertools import product
from hashlib import sha256
from math import comb

assert __debug__
ZERO,ONE=F(0),F(1)
multi=list(product(range(3),repeat=3))

def dec(q,digits=20,up=False):
    nine=10**digits
    num=q.numerator*nine
    v=(-((-num)//q.denominator) if up else num//q.denominator)
    return f"{v//nine}.{v%nine:0{digits}d}"

def box(lo,hi,digits=20):
    return '['+dec(lo,digits)+', '+dec(hi,digits,True)+']'

def candidate(q):
    w=(1+q+q*q)**2*(1-2*q-q*q)
    a=q*q*(q**4+4*q**3+6*q*q+2*q+2)/w
    m=(3*q*q+4*q+2)/(3*w)
    return a,m

def sign_poly(q):
    a,m=candidate(q)
    return (1+a/2-m)**3-27*a*a/16

def isolate():
    l,r=F(12,100),F(13,100)
    assert sign_poly(l)>0>sign_poly(r)
    for _ in range(135):
        c=(l+r)/2
        if sign_poly(c)>0:
            l=c
        else:
            r=c
    assert sign_poly(l)>0>=sign_poly(r)
    a0,m0=candidate(l); a1,m1=candidate(r)
    assert F('0.037522')<a0<a1<F('0.037523')
    assert F('0.885323')<m0<m1<F('0.885324')
    y0,y1=F('0.21'),F('0.22')
    assert 4*y0**3<a0<a1<4*y1**3
    for _ in range(115):
        y=(y0+y1)/2
        if 4*y**3<a0: y0=y
        elif 4*y**3>a1: y1=y
        else: break
    assert 4*y0**3<=a0<a1<=4*y1**3
    assert y1-y0<F(1,10**30)
    print("q",box(l,r,27),"y",box(y0,y1,27))
    print("G",box(a0,a1,27),"separator",box(m0,m1,25))
    print("G percent",box(100*a0,100*a1,22))
    print("Missed percent",box(100*a0/(1+a0),100*a1/(1+a1),22))
    print("t",box((1-r)/(1+r),(1-l)/(1+l)),
          "d",box(2*y0/(1-y0),2*y1/(1-y1)))
    return (l+r)/2,(y0+y1)/2,a0,a1

# Exact tensor-product coefficients, using only evaluations at rational nodes.
# Values at 0, 1/2 and 1 determine all degree-two Bernstein coefficients.
def coeff3(fn):
    value={I:fn([F(w,2) for w in I]) for I in multi}
    for j in range(3):
        for I in multi:
            if I[j]==1:
                l=I[:j]+(0,)+I[j+1:]; r=I[:j]+(2,)+I[j+1:]
                value[I]=2*value[I]-(value[l]+value[r])/2
    return value

def transform(n):
    # Invert Bernstein collocation on the distinct nodes i/(n+1), i=0..n.
    s=n+1
    V=[]
    for i in range(s):
        x=F(i,s)
        V.append([comb(n,k)*x**k*(1-x)**(n-k) for k in range(s)]
                 +[F(j==i) for j in range(s)])
    for i in range(s):
        pivot=V[i][i]
        assert pivot
        V[i]=[u/pivot for u in V[i]]
        for j in range(s):
            if j!=i:
                V[j]=[u-V[j][i]*v for u,v in zip(V[j],V[i])]
    assert all(V[i][j]==(i==j) for i in range(s) for j in range(s))
    return [row[s:] for row in V]

def donor(q,X,a,m):
    E=ONE
    p=b=T=ZERO
    for j,x in enumerate(X):
        r=(1-q)*x
        E=E*(1-r/2 if j==0 else 1-r)
        old,T=T,1+q-2*q*E
        b=r*((old+T)/2-b)
        p+=b
    return ((2*q*(1-(1+a)*E)+a*(1+q))*(1+q)-2*q*m*p)/(1-q)

def receiver(y,X,a,m):
    x,u,v=X
    b=p=x/2
    for r in (u,v):
        b=r*(1-b); p+=b
    D=(1+y-y*x)*(1+y-y*u)*(1+y-y*v)
    return (2*y*(m*p-1)+(1-y)*a)*D+y*(2-x)*(1+y)*(1+y-u)*(1+y-v)

def signs(fn,n,parts,skip):
    matrix=transform(n)
    low=None; count=0; data=sha256()
    for a,m in product([F('0.037522'),F('0.037523')],[F('0.885323'),F('0.885324')]):
        for j in range(parts):
            values=[coeff3(lambda X: fn(F(j*(n+1)+i,parts*(n+1)),X,a,m)) for i in range(n+1)]
            off=coeff3(lambda X: fn((j+F(7,13))/parts,X,a,m))
            for I in multi:
                if I in skip: continue
                coeffs=[sum(w*val[I] for w,val in zip(line,values)) for line in matrix]
                # Additional interpolation checks at independent points.
                t=F(7,13)
                est=sum(comb(n,k)*t**k*(1-t)**(n-k)*u for k,u in enumerate(coeffs))
                assert est==off[I]
                for val in coeffs:
                    assert val>0,(fn.__name__,I,j,val)
                    data.update((str(val)+"\n").encode("ascii"))
                    if low is None or val<low: low=val
                    count+=1
    print(fn.__name__,count,"strict positives, minimum",low,"SHA256",data.hexdigest())

def feature(w,H,v,K):
    # Direct AMTD law and shifted energy balance. Independent of the envelopes.
    T=term=P=S=ZERO
    for inlet,hot,ua in zip(H,v,K):
        gap=inlet-T
        r=2/(1+w*(2/ua+1/hot))
        old=T; T+=r*gap
        Q=w*(T-old)
        A=inlet-T; B=inlet-Q/hot-old
        assert min(gap,A,B,T-old)>0 and Q==ua*(A+B)/2
        term=r*(old+T-term)
        P+=term
        S+=r*(old+T-S)
    return P/2,T*w,S/2

def plant(x,hs,us):
    K=[2*x/(1/u-F(1,4)) for u in us]
    return hs,[4*x]*3,K

def construct(q,y,lo,hi):
    t=(1-q)/(1+q); d=2*y/(1-y)
    xd,xr=ONE,(1-t)/d
    assert xd+xr==t+xr*(1+d)
    prev=ZERO
    for k in [2,3,4,6,8,12,18,24]:
        eps=F(1,10**k)
        D=plant(xd,[ONE]*3,[t*(1-eps)]*3)
        pd,rd,_=feature(xd,*D)
        _,sd,md=feature(t,*D)
        u=[eps,1-eps,1-eps]
        inlets=[(1+eps)/(2*eps),1+eps*(2-eps)/(2*(1-eps)),1+eps+eps*(2-eps)/(2*(1-eps))]
        pr=feature(xr,*plant(xr,inlets,u))[0]
        R=plant(xr,[H*pd/pr for H in inlets],u)
        p,rr,_=feature(xr,*R)
        _,sr,mr=feature(xr*(1+d),*R)
        g=(sd+sr)/(rd+rr)-1
        assert p==pd and prev<g<lo and mr>md
        prev=g
        print("eps=1e-%d gain percent"%k,box(100*g,100*g,20),
              "deficit",box(lo-g,hi-g,26))
    assert hi-prev<F(1,10**22)

if __name__=="__main__":
    q,y,l,r=isolate()
    signs(donor,5,8,{(2,2,2)})
    signs(receiver,4,2,{(0,0,0),(0,2,2)})
    construct(q,y,l,r)
    print("PASS. Exact rational signs and eight strictly feasible networks.")
