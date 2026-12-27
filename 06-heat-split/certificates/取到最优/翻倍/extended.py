"""Attained optimum enclosures. Extends the donor cuts and independently
checks the donor inequalities by direct enumeration for n<=9, insertion
otherwise. With --dp, use the reference run-based algorithm for comparison.
"""
from fractions import Fraction as F
import csv
from pathlib import Path
from math import lcm
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"结构"))
import finite as ref
from threshold import P, q, positive
if not __debug__: raise RuntimeError('Run Python without -O')

def points(n,x):
    if n<33:return ref.cuts(n,x)
    return [(x,100)]+[(F(v,1000),w) for v,w in [[489,100],[493,99],[499,97],[504,95],[510,93],[518,90],[527,87],[540,83],[555,79],[570,75],[585,71],[602,65],[628,60],[655,51],[695,40],[750,29]]]+[(F(1),0)]

def entries():
    for p in (Path(ref.__file__).with_name("contacts.csv"),Path(__file__).with_name("four.csv")):
        with p.open(encoding="ascii") as r:
            for row in list(csv.reader(r))[1:]:
                yield tuple(map(int,row))

def verify(n,a,b,z,full_dp=False):
    parts=points(n,F(a//10**30,10**6))
    polys=[ref.runs(n,k) for k in (0,1)]
    m,v,J=ref.contact(n,a,b,polys[1][1,n],parts[1][0])
    k=m.a*ref.SCALE//ref.FIX
    M=F(k,ref.SCALE)
    assert M<m.lo()<=m.hi()<F(k+1,ref.SCALE)
    if n==4: assert v.lo()>=F(409,1000) and J.lo()>=F(51,100)
    if n==5: assert v.lo()>=F(459,1000) and J.lo()>=F(45,100)
    assert ref.receiver(n,M,v.lo(),True)<J.lo()
    ref.receiver(n,M,v.hi(),True)
    l=F(0)
    for i,(r,factor) in enumerate(parts):
        assert l<r<=1
        if i<2: nu,j=v.hi(),J.hi()
        else:
            nu=F(factor*z,100*ref.UNIT)
            j=ref.receiver(n,M,nu)
        if full_dp:
            ok,key=ref.donor(n,M,nu,j,polys,l,r,i<2)
            if not ok: raise ArithmeticError((n,l,r,key))
        else:
            certify_piece(n,M,nu,j,l,r,i<2,m.hi() if i<2 else M,J.lo() if i<2 else j)
        l=r
    assert l==1
    print(n,ref.decimal(k),ref.decimal(k+1),len(parts),flush=True)

def certify_piece(n,M,nu,J,l,r,contact,Mupper,Jlower):
    base=lcm(M.denominator,nu.denominator,J.denominator)
    m,v,j=int(base*M),int(base*nu),int(base*J)
    s=lcm(l.denominator,r.denominator)
    L,R=int(l*s),int(r*s)
    def check(h2,mu2,p2):
        p=m*(1-q)+(base+m)*q*h2-v*q*mu2-j*q*p2
        positive(p,L,R,s,True)
    if not contact:
        score=b=P([0])
        for i in range(1,n+1):
            h2=2-(1+q)*q**(i-1)
            b=(1-q)*(h2-b)
            score=score+b
        check(h2,2,score)
    if not v:return
    if n<=9:
        # Exact short words, no dynamic programming or prior run-score code.
        for word in range(1,2**n-1):
            e=word%2; k=0
            p=b=P([0])
            for ix in range(n):
                if not ((word>>ix)&1):
                    b=P([0]);continue
                k+=1
                h=2-e*q**(k-1)-(2-e)*q**k
                b=(1-q)*(h-b)
                p=p+b
            mu=1+q if k==1 and e else 2+2*q if k==1 else 2+q if e and k==2 else 2
            check(h,mu,p)
        return
    # On the part where M(1-q)/(2q) >= nu, monotonicity of p/h suffices
    # apart from the special vertices. Use the insertion estimate elsewhere.
    t=M/(M+2*nu)
    if t>=r: cutoff=3
    else:
        ll=max(l,t)
        cutoff=next((k for k in range(3,n) if (1+Mupper)*r**(k-1)<Jlower*ll*min((1-r)/2,ll)),n)
    for k in range(1,cutoff):
        for e in (0,1):
            mu=1+q if k==1 and e else 2+2*q if k==1 else 2+q if k==2 and e else 2
            h=2-e*q**(k-1)-(2-e)*q**k
            upper=(1-q)*sum(2-e*q**(a-1)-(2-e)*q**a for a in range(1,k+1))
            try: check(h,mu,upper)
            except AssertionError as err:
                raise AssertionError((n,float(l),float(r),k,e,cutoff)) from err

if __name__=='__main__':
    rows={n:w for n,*w in entries()}
    assert sorted(rows)==list(range(4,37))
    dp="--dp" in sys.argv
    chosen=[int(s) for s in sys.argv[1:] if not s.startswith("--")]
    print('n  lower bound              upper bound                donor intervals')
    for n in chosen or sorted(rows):verify(n,*rows[n],full_dp=dp)
    print("PASS. Common contact with", "run-based DP" if dp else "direct short words and insertion bounds")
