"""Audit AMTD certificates and derive exact total budgets N=9..39.
No optimizer. Python 3.10+, standard library. Uses finite.py for compensated
donor words in 12 small cases. Contact and plant tests are separate.
"""
from collections import defaultdict
import csv
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Do not disable assertions.")
ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / '翻倍'
sys.path.insert(0, str(ROOT / '结构'))
import finite


def evaluate(rows, w):
    # Reverse accumulation in temperature coordinates. No dQ recursion.
    theta = F(0)
    stages = []
    for i, row in enumerate(rows, 1):
        assert int(row[1]) == i
        hot, v, K = map(F, row[4:])
        r = 2*v*K / (w*(2*v+K)+K*v)
        lift = r*(hot-theta)
        assert min(v, K, w, hot, lift, 1-r, 1-w*r/v) > 0
        stages.append((lift, r, theta+lift/2))
        theta += lift
    alpha = weight = F(1)
    lost = score = F(0)
    for lift, r, midpoint in reversed(stages):
        lost += alpha*lift*(1-r/2)
        score += weight*r*midpoint
        alpha *= 1-r
        weight = 1-r*weight
    return w*theta, score, theta-lost


def plants():
    targets = [F(x) for x in ('1/100','3/100','1/20','1/10','1/4','1/3','1/2','3/4','1')]
    sizes = [4,5,6,7,11,12,17,26,39]
    for filename in ['crossings.csv', 'plant39.csv']:
        groups = defaultdict(list)
        direct = filename == 'plant39.csv'
        with (DATA / filename).open(encoding='ascii') as fp:
            reader = csv.reader(fp)
            next(reader)
            for row in reader:
                groups[F(1) if direct else F(row.pop(0))].append(row)
        assert sorted(groups) == ([1] if direct else targets)
        for M, plant in sorted(groups.items()):
            assert len(plant) == sizes[targets.index(M)]
            assert set(r[0] for r in plant) == {'D','R'}
            info = []
            for tag in ('D','R'):
                rows = [r for r in plant if r[0] == tag]
                (x,w), = {(F(r[2]),F(r[3])) for r in rows}
                V,c,m = evaluate(rows,x)
                U,_,z = evaluate(rows,w)
                info.append((x-w,V,U,c,m,z))
            D,R = info
            assert D[0] == -R[0] > 0 and D[3] == R[3] and D[4] < R[4]
            gain = (D[2]+R[2])/(D[1]+R[1])-1
            assert gain > M
            if direct:
                assert D[5] == R[5]
                assert F('1.001076814982615387685708') < gain < F('1.001076814982615387685709')
            else:
                assert D[5] > R[5]
        print('Reverse differentiation PASS:', filename, len(groups), 'plants')


def eight():
    # Independent 6+2 witness showing that the total-budget identity fails at 8.
    q,s,e = F(7,25),F(91,200),F(1,1000)
    t,d = (1-q)/(1+q),2*s/(1-s)
    x = (1-t)/d
    def branch(rate,low,count):
        u = low*(1-e)
        v = 4*rate
        K = 2*rate/(1/u-F(1,4))
        return [[None,i+1,0,0,(1+(i-1)*e if i else 0)+(e if i else 1)*(low+u)/(2*u),v,K] for i in range(count)]
    D,R = branch(F(1),t,6),branch(x,F(1),2)
    V,p,m = evaluate(D,F(1))
    scale = p/evaluate(R,x)[1]
    for row in R:
        row[4] *= scale
    U,c,z = evaluate(R,x)
    V1,_,m1 = evaluate(D,t)
    U1,_,z1 = evaluate(R,x*(1+d))
    assert p==c and z>m and z1<m1 and 1+x==t+x*(1+d)
    gain = (U1+V1)/(U+V)-1
    assert F('0.1490448898') < gain < F('0.1490448899')
    print('PASS. At N=8 the 6+2 plant exceeds I_5.')


def score2(n):
    # 2*p(q), integer coefficients. Solve b_i=(1-q)(2-q^(i-1)-q^i-b_(i-1)).
    p = [0]*(n+2)
    b = p[:]
    for i in range(1,n+1):
        a = [-x for x in b]
        a[0] += 2
        a[i-1] -= 1
        a[i] -= 1
        assert a[-1] == 0
        b = [v-u for u,v in zip([0]+a,a)]
        p = [u+v for u,v in zip(p,b)]
    return p


def residual(n,M,J):
    # W=2q(h+MU-Jp), without the linear term -2nu*q.
    w = [M] + [-J*t for t in score2(n)]
    w[1] += 2+M
    w[n] -= 1+M
    w[n+1] -= 1+M
    return w


def bernstein(poly):
    d = len(poly)-1
    v = [u/F(comb(d,j)) for j,u in enumerate(poly)]
    return [sum(comb(k,j)*v[j] for j in range(k+1)) for k in range(d+1)]


def cut(v,t):
    # de Casteljau split.
    L,R = [],[]
    while v:
        L.append(v[0])
        R.append(v[-1])
        v = [(1-t)*u+t*w for u,w in zip(v,v[1:])]
    return L, R[::-1]


def positive(v, depth=0):
    assert v[0] > 0 and v[-1] >= 0 and depth < 20
    if min(v) >= 0:
        return
    for piece in cut(v,F(1,2)):
        positive(piece,depth+1)


def contact_tests(n,a,b):
    # Monotone exact rational bounds. No fixed-grid interval arithmetic.
    last = F(33,100) if n==4 else F(1,2)
    x0,x1 = F(a-2,10**36),F(a+2,10**36)
    assert 0<x0<x1<last
    def donor(q):
        p = dp = 0
        for coef in reversed(score2(n)):
            p,dp = q*p+coef,p+q*dp
        h = 1-(1+q)*q**(n-1)/2
        dh = -q**(n-2)*(n-1+n*q)/2
        return p/2,dp/2,h,dh,h+(1-q)/(2*q)
    def mu(s):
        return (1-s)**2*(1+2*s)
    def ybox(x):
        p = donor(x)[0]
        lo,hi = F(b-10**8,10**36),F(b+10**8,10**36)
        assert 0<lo<hi<1 and p*mu(lo)>1>p*mu(hi)
        for _ in range(64):
            s = (lo+hi)/2
            if p*mu(s)>1:
                lo = s
            else:
                hi = s
        return lo,hi
    def bounds(l,r,u,v):
        # p,h,U decrease in x. B, mu, 1-y^2 decrease in y.
        P,_,H,_,U = donor(l)
        p,_,h,_,t = donor(r)
        B,b = (1-u)/(2*u),(1-v)/(2*v)
        m = (p*(1-v*v)-H)/(U+P*B)
        M = (P*(1-u*u)-h)/(t+p*b)
        assert 0<m<=M<4*u**3
        low = (1-M/(4*u**3))/(3*(1-u))
        high = (1-m/(4*v**3))/(3*(1-v))
        j = 1-v*v-M*B-high*mu(u)
        J = 1-u*u-m*b-low*mu(v)
        assert 0<low<=high and 0<j<=J
        return m,M,j,J,low,high
    signs = []
    for x in (x0,x1):
        m,M,j,J,_,_ = bounds(x,x,*ybox(x))
        p,dp,h,dh,U = donor(x)
        assert dp<0 and dh<0
        l = (1+M)*dh-M/(2*x*x)-j*dp
        r = (1+m)*dh-m/(2*x*x)-J*dp
        assert l<=r and (l>0 or r<0)
        signs.append(l>0)
    assert signs[0] != signs[1]
    m,M,j,J,v0,v1 = bounds(x0,x1,ybox(x1)[0],ybox(x0)[1])
    if n==4:
        assert F('0.409')<=v0<=v1<=F('0.410') and m>F('0.0859') and j>F('0.510')
    elif n==5:
        assert F('0.459')<=v0<=v1<=F('0.460') and m>F('0.139') and j>F('0.450')
    else:
        assert 8*m>=3*v1
    # Alternative first-region proof via curvature, without synthetic division.
    for u in (j,J):
        w = residual(n,M,u)
        d2 = [k*(k-1)*w[k] for k in range(2,len(w))]
        assert min(cut(bernstein(d2),last)[0]) > 1
    k = int(m*10**22)
    assert F(k,10**22) < m <= M < F(k+1,10**22)
    return F(k,10**22)


def separator(k,M,nu):
    # Find a rational separator from the sole critical point of R_k.
    # All acceptance tests below concern exact polynomials.
    assert k in (1,2) and 0 <= nu <= F(1,2) and 8*M >= 3*nu
    lo,hi = F(0),F(1)
    for _ in range(32):
        s = (lo+hi)/2
        val = s*s if k==1 else (1-2*nu)*(s*s+2*s**3)+6*nu*s**4
        if val < M:
            lo = s
        else:
            hi = s
    s = hi
    R = (2-s**(k-1)*(1+s)-M*(1-s)/s)/k - nu*(1-s)**2*(1+(k-1)*s)
    j = max(1,int(R*100000)+1)
    J = F(j,100000)
    if k==1:
        assert nu==0
        p = [M, J-1-M, F(1)]
    else:
        p = [M, 2*(J-1+nu)-M, 1-2*nu, 1-2*nu, 2*nu]
    positive(bernstein(p))
    return J


def budget(n,M):
    # Total N=n+3. Only D<=n+2 vs R<=1 and D<=n+1 vs R<=2
    # fall outside the common cap, once D>=3.
    J1 = separator(1,M,F(0))
    positive(bernstein(residual(n+2,M,J1)))
    J2 = separator(2,M,F(0))
    w = bernstein(residual(n+1,M,J2))
    extra = 0
    if n<18:
        c = F(43,100)
        w = cut(w,c)[1]
        nu = F(9,20)
        J3 = separator(2,M,nu)
        extra = int(100000*J3)
        polys = [finite.runs(n+1,e) for e in (0,1)]
        l = F(0)
        for r in map(F,('0.20','0.30','0.35','0.40','0.43')):
            passed,why = finite.donor(n+1,M,nu,J3,polys,l,r)
            assert passed, (n,l,r,why)
            l = r
        assert l==c
    positive(w)
    print(f'{n+3:2} {n:2}  {finite.decimal(int(M*10**22))}  {int(100000*J1):5}  {int(100000*J2):5}  {extra:5}')


if __name__=='__main__':
    plants()
    eight()
    rows = []
    for path in (ROOT/'结构'/'contacts.csv', DATA/'four.csv'):
        with path.open(encoding='ascii') as fp:
            rows.extend(tuple(map(int,row)) for row in list(csv.reader(fp))[1:])
    assert [n for n,*_ in rows] == list(range(4,37))
    results = {n:contact_tests(n,a,b) for n,a,b,_ in rows}
    archived = {int(r[0]):F(r[1]) for r in map(str.split,(DATA/'extended.txt').read_text(encoding='ascii').splitlines()[1:-1])}
    assert results==archived
    print("PASS. 33 contact intervals. W'' > 1 on each first region.")
    print(' N  n  lower bound on I_n         J1     J2    J2*  (J in units of 1e-5)')
    for n in range(6,37):
        budget(n,results[n])
    print('PASS. Complementary pairs excluded for all 31 total budgets N=9..39.')

