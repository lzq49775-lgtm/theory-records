"""Sharp total AMTD budgets N=4..8. Rational certificates, Python >=3.10.
See README.md for the analytical reduction. No project imports or solver.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import csv

if not __debug__:
    raise RuntimeError('Run without -O')

XS = 10**44
S = 10**32

def fmt(i):
    return f'{i//S}.{i%S:032d}'

def ceil(x):
    return F(-((-x*S)//1),S)

def rows():
    with Path(__file__).with_name('pairs.csv').open(encoding='ascii') as f:
        return [tuple(map(int,r)) for r in list(csv.reader(f))[1:]]


# Exact sign tests on univariate polynomials, stored in ascending order.
def bernstein(poly,l,r):
    d = len(poly)-1
    # Substitute q=l+(r-l)t and convert t^j to degree-d controls.
    transformed = [
        (r-l)**j*sum(poly[i]*comb(i,j)*l**(i-j) for i in range(j,d+1))
        for j in range(d+1)]
    return [sum(transformed[j]*F(comb(i,j),comb(d,j)) for j in range(i+1))
            for i in range(d+1)]

def positive(poly,l=F(0),r=F(1),allow_one=False,depth=0):
    assert 0<=l<r<=1 and depth<16
    b = bernstein(poly,l,r)
    assert b[0]>0 and (b[-1]>0 or (allow_one and r==1 and b[-1]==0))
    if min(b)>=0:
        return 1
    mid = (l+r)/2
    return (positive(poly,l,mid,allow_one,depth+1)
            + positive(poly,mid,r,allow_one,depth+1))


# Full donor in thermal coordinates and monotone matching of endpoint slopes.
def donor(n,x):
    b = db = p = dp = F(0)
    for i in range(1,n+1):
        h = 1-(1+x)*x**(i-1)/2
        dh = -(x**(i-1)+(i-1)*(1+x)*x**max(0,i-2))/2
        b,db = (1-x)*(h-b), -(h-b)+(1-x)*(dh-db)
        p += b
        dp += db
    return p,dp,h,dh,h+(1-x)/(2*x)

def receiving(k,s):
    return ((2-(1+s)*s**(k-1))/k,
            (1-s)/(k*s),
            (1-s)**2*(1+(k-1)*s))

def ybox(n,k,x):
    p = donor(n,x)[0]
    assert p>1
    lo,hi = F(0),F(1)
    for _ in range(200):
        s = (lo+hi)/2
        if p*receiving(k,s)[2]>1:
            lo = s
        else:
            hi = s
    assert 0<lo<hi<1 and p*receiving(k,lo)[2]>1>=p*receiving(k,hi)[2]
    return lo,hi

def bounds(n,k,l,r,u,v):
    # l<=x<=r and u<=y<=v. Capital variables are upper bounds.
    P,_,H,_,U = donor(n,l)
    p,_,h,_,t = donor(n,r)
    A,B,C = receiving(k,u)
    a,b,c = receiving(k,v)
    m = (p*a-H)/(U+P*B)
    M = (P*A-h)/(t+p*b)
    assert 0<m<=M
    z = k-1
    nu = (1+2*z*u-M/u**2)/(2*(1-u)*(1+3*z*v))
    Nu = (1+2*z*v-m/v**2)/(2*(1-v)*(1+3*z*u))
    assert 0<nu<=Nu<F(1,2)
    j,J = a-M*B-Nu*C,A-m*b-nu*c
    assert 0<j<=J
    return m,M,nu,Nu,j,J

def contact(n,k,a,cut):
    x0,x1 = F(a,XS),F(a+1,XS)
    assert 0<x0<x1<cut<1
    intervals = []
    for x in (x0,x1):
        y = ybox(n,k,x)
        m,M,_,_,j,J = bounds(n,k,x,x,*y)
        p,dp,h,dh,U = donor(n,x)
        assert dp<0 and dh<0
        low = dh*(1+M)-M/(2*x*x)-j*dp
        high = dh*(1+m)-m/(2*x*x)-J*dp
        assert low<=high
        intervals.append((low,high,y))
    assert intervals[0][1]<0<intervals[1][0]
    u,v = intervals[1][2][0], intervals[0][2][1]
    m,M,_,Nu,j,J = bounds(n,k,x0,x1,u,v)
    i = int(m*S)
    assert F(i,S)<m<=M<F(i+1,S)
    return i,ceil(Nu),F(int(j*S),S),ceil(J)


def vertex(n,word,M,nu,J):
    # Polynomial 2q*L at a nonzero donor vertex. The LSB is the first stage.
    assert 0<word<2**n
    e = word&1
    p = [0]*(n+2)
    b = p[:]
    m = 0
    for i in range(n):
        if not (word>>i)&1:
            b = [0]*(n+2)
            continue
        m += 1
        h = [0]*(n+2)                     # 2*h
        h[0] = 2
        h[m-1] -= e
        h[m] -= 2-e
        t = [a-u for a,u in zip(h,b)]
        assert t[-1]==0
        b = [a-u for a,u in zip(t,[0]+t)] # twice the updated score
        p = [a+u for a,u in zip(p,b)]
    # Twice the compensated marginal is a+b*q.
    if e and m==1:
        a,b = 1,3 if n==3 else 1
    elif m==1:
        a,b = 2,2
    elif e and m==2 and n>3:
        a,b = 2,1
    else:
        a,b = 2,0
    out = [M]+[(1+M)*v-J*w for v,w in zip(h,p)]
    out[1] -= M+nu*a
    out[2] -= nu*b
    return out

def low_donors(n,M,nu,J,cut,skip_full):
    blocks = 0
    for word in range(1,2**n-int(skip_full)):
        blocks += positive(vertex(n,word,M,nu,J),F(0),cut)
    return blocks

def high_donor(n,M,J,cut):
    return positive(vertex(n,2**n-1,M,F(0),J),cut,F(1),True)

def audit_words(n):
    # Evaluate from nominal outlet temperatures, without h_i or run formulas.
    # Four independent coefficient vectors (constant, M, nu, J) are tested
    # simultaneously at n+3 distinct points for degree <= n+2.
    count = 0
    for word in range(1,2**n):
        base = vertex(n,word,0,0,0)
        polys = [base]+[[u-v for u,v in zip(vertex(n,word,*weights),base)]
                         for weights in ((1,0,0),(0,1,0),(0,0,1))]
        assert all(len(poly)==n+3 for poly in polys)
        for j in range(1,n+4):
            q = F(j,n+4)
            t = (1-q)/(1+q)
            T = b = score = F(0)
            for i in range(n):
                r = (1-q)*((word>>i)&1)
                V = t+(1-t)*r/2 if i==0 else T+r*(1-T)
                b = r*((T+V)/2-b)
                score += b
                T = V
            e,tails = word&1,(word>>1).bit_count()
            mu = F(1) if tails else F(e,2)
            if tails==0:
                mu += (3 if n==3 else 1)*q/2
            elif tails==1:
                mu += q*(1-e) if n==3 else q*(1-F(e,2))
            expected = [(T-t)/(1-t),T/(1-t),-mu,-score]
            for poly,w in zip(polys,expected):
                y = F(0)
                for v in reversed(poly):
                    y = q*y+v
                assert y==2*q*w
        count += 1
    return count

def pair(n,k,a,c,j0):
    cut = F(c,100)
    J0 = F(j0,1000)
    i,nu,j,J = contact(n,k,a,cut)
    m,M = F(i,S),F(i+1,S)
    assert 0<nu<F(1,2) and j>0
    # Full contact: W'' is independent of nu, decreasing in M and affine in J.
    blocks = 0
    for u in (j,J):
        p = vertex(n,2**n-1,M,F(0),u)
        d2 = [v*(v-1)*p[v] for v in range(2,len(p))]
        d2[0] -= 1
        blocks += positive(d2,F(0),cut)
    blocks += low_donors(n,m,nu,J,cut,True)
    # For q>=cut use an unpenalized separator for both sides.
    P = [m,k*J0-2-m] + [F(0)]*k
    P[k] += 1
    P[k+1] += 1
    blocks += positive(P)
    blocks += high_donor(n,m,J0,cut)
    return i,blocks


def other_receivers():
    # If both lengths are <=n and the receiver has >=3 stages, n=3,4,5.
    # The full receiver and any even m>=4 are bounded by 2/n and 2/m.
    limits = {}
    for n,M,nu,J,cut in [(3,F('0.060'),F(0),F('.850'),F(1)),
                         (4,F('0.106'),F(0),F('.787'),F(1)),
                         (5,F('0.148'),F('.375'),F('.500'),F('.40'))]:
        def receiver(v,j):
            assert 8*M>=3*v>=0 and n*j>=2 and (n<5 or 4*j>=2)
            return positive([M,2*j-2-M+2*v,0,2-6*v,4*v])
        receiver(nu,J)
        if nu:
            low_donors(n,M,nu,J,cut,False)
            J0 = F('.750')
            receiver(F(0),J0)
            high_donor(n,M,J0,cut)
        else:
            high_donor(n,M,J,F(0))
        limits[n+3] = M
    return limits


def main():
    data = rows()
    assert [(n,k) for n,k,*_ in data] == [(n,k) for n in range(3,8)
                                           for k in (1,2) if n+k<=8]
    assert sum(audit_words(n) for n in range(3,8)) == 243
    best = {}
    caps = other_receivers()
    print('D R  lower bound                         upper bound                         blocks')
    for n,k,a,c,j0 in data:
        i,count = pair(n,k,a,c,j0)
        print(n,k,fmt(i),fmt(i+1),count)
        best.setdefault(n+k,[]).append((i,n,k))
    print('N   D+R    lower bound                         upper bound')
    for N in range(4,9):
        ordering = sorted(best[N],reverse=True)
        i,n,k = ordering[0]
        assert all(i>j+1 for j,_,_ in ordering[1:])
        assert F(i,S)>caps.get(N,0)
        print(f'{N}   {n}+{k}    {fmt(i)}  {fmt(i+1)}')
    print('PASS. Strict enclosures of width 1e-32 for all nine pairs and five total budgets.')

if __name__=='__main__':
    main()
