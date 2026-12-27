from pathlib import Path
import csv, json, math, sympy as sy
from fractions import Fraction as F
from functools import lru_cache

prior=[F(i,29) for i in (29,21,18,18)]
M=F(29,18)
W=F(1,2)
def solve(A,b):
    X,params=sy.Matrix(A).gauss_jordan_solve(sy.Matrix(b))
    assert params.rows==0
    return [F(int(v.p),int(v.q)) for v in X]

@lru_cache(None)
def T(j,x):
    return sum(math.comb(j,2*h)*x**(j-2*h)*(x*x-1)**h for h in range(j//2+1))

def obs(j,z,power):
    return (z*F(2,3))**j if power else T(j,2*z-2)

def check(A,k,eps,power):
    for side in (1,-1):
        assert all(w>=0 and W<=z<=3*W for z,s,w in A if s==side)
        assert [sum(w*z**j for z,s,w in A if s==side) for j in range(4)]==prior
    ratios=[abs(sum(s*w*obs(j,z,power) for z,s,w in A))/(2*eps) for j in range(4,k+1)]
    assert max(ratios)<=1
    lo=0
    for z,s,w in A:
        u=z*z-W**2
        d=10**40
        n=math.isqrt(u.numerator*d*d//u.denominator)
        assert (F(n,d))**2<=u<(F(n+1,d))**2
        lo+=s*w*u*F(n+(s<0),d)
    return M*lo*500000,ratios.index(max(ratios))+4

def finite(row,eps,power):
    L=[(W+F(i,2**27),s) for i,s,wt in row['support']]
    assert all(type(i)==type(s)==int and s in (1,-1) for i,s,wt in row['support'])
    A=[[(s==h)*z**j for z,s in L] for h in (1,-1) for j in range(4)]
    b=prior*2
    for j,v in enumerate(row['a']):
        if j>=4 and v:
            A.append([s*obs(j,z,power) for z,s in L])
            b.append(2*eps*(1 if v>0 else -1))
    return [(z,s,w) for (z,s),w in zip(L,solve(A,b))]

def allpower(row):
    L=[]
    for s,key in [(1,'plus'),(-1,'minus')]:
        Z=[F(i,1000) for i,j in row[key]]
        V=[F(j,10**16) for i,j in row[key]]
        assert max(Z)<=F(7,5)
        A=[[z**j for z in Z[:4]] for j in range(4)]
        b=[prior[j]-sum(v*z**j for z,v in zip(Z[4:],V[4:])) for j in range(4)]
        V[:4]=solve(A,b)
        L.extend((z,s,v) for z,v in zip(Z,V))
    return L

x,y=sy.symbols("x y")
def upper(row,eps,power,ceiling):
    a=list(map(F,row['a']))
    h=list(map(F,row['h']))
    k=row['k']
    assert len(h)==4 and len(a)==k+1
    c=[F(i,29) for i in (29,-16,11,-16)]
    h[0]=ceiling/10**6-eps*sum(map(abs,a[4:]))-sum(z*v for z,v in zip(c[1:],h[1:]))
    p=sum(v*(((x+2)/3)**j if j>=4 and power else sy.chebyshevt(j,x)) for j,v in enumerate(a))
    H=sum(v*sy.chebyshevt(j,x) for j,v in enumerate(h))
    d=1-y**2
    n=3*y**2-1
    for sign in (1,-1):
        coeff=sy.Poly(H+sign*p,x,domain=sy.QQ)
        expr=sum(v*n**j*d**(k-j) for (j,),v in coeff.terms()) - sign*M*y**3*d**(k-3)
        poly=sy.Poly(expr,y,domain=sy.QQ).clear_denoms(convert=True)[1]
        assert poly.nth(0)>0
        end=sy.Rational(70710678118654752441,10**20)
        assert 2*end**2>1
        assert not poly.intervals(inf=0,sup=end)

data=list(csv.DictReader(Path('verified.csv').read_text().splitlines()))
rows=json.loads(Path('candidates.json').read_text())
assert len(data)==len(rows)==24
for i,(row,tab) in enumerate(zip(rows,data)):
    k,eps,power=row['k'], F(1,10**row['digits']),row['kind']=='power'
    assert (k,eps,row['kind'])==(int(tab['k']),F(tab['epsilon']),tab['basis'])
    L=finite(row,eps,power)
    lo,_=check(L,k,eps,power)
    assert F(tab['lower_ppm'])<=lo
    upper(row,eps,power,F(tab['upper_ppm']))
    print(i+1,len(L),float(lo),flush=True)
for row in json.loads(Path('pairs.json').read_text()):
    L=allpower(row)
    eps=F(1,10**row['digits'])
    assert F(14,15)**321<=2*eps
    lo,j=check(L,320,eps,True)
    print(row['digits'],len(L),lo*10**9//1,j)
print('SymPy',sy.__version__)
