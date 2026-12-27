"""Strict bounds for noisy number-probability moments. Only Python stdlib."""
import csv
import json
import math
from fractions import Fraction as Q
from pathlib import Path

from polynomial import add, mul, scale, lincomb, cheb, bern, certify, require, out

ROOT = Path(__file__).resolve().parent
DEN = 2**27
C = [Q(i,29) for i in (29,-16,11,-16)]  # E T_j(2z-2), j=0..3
M = Q(29,18)

def exact_solve(A,b):
    """Fraction-free elimination. Redundant rows allowed, followed by direct check."""
    n=len(A[0])
    require(len(b)==len(A)>=n and all(len(r)==n for r in A),"invalid support size")
    B=[]
    for row,v in zip(A,b):
        r=[Q(x) for x in row+[v]]
        den=math.lcm(*(x.denominator for x in r))
        B.append([int(x*den) for x in r])
    d=1
    for j in range(n):
        pivot=next((i for i in range(j,len(B)) if B[i][j]),None)
        require(pivot is not None,"rank-deficient support")
        B[j],B[pivot]=B[pivot],B[j]
        for i in range(j+1,len(B)):
            u,v=B[j][j],B[i][j]
            for l in range(j+1,n+1):
                B[i][l],rem=divmod(u*B[i][l]-v*B[j][l],d)
                require(not rem,"nonintegral elimination")
            B[i][j]=0
        d=B[j][j]
    x=[Q(0)]*n
    for j in reversed(range(n)):
        x[j]=(Q(B[j][n])-sum(B[j][l]*x[l] for l in range(j+1,n)))/B[j][j]
    require(all(sum(y*z for y,z in zip(row,x))==v for row,v in zip(A,b)),"inconsistent equations")
    return x

def readings(z,k,kind):
    require(kind in ("power","cheb") and k>=4,"bad model")
    x=2*z-2
    vals=[Q(1),x]
    for j in range(2,k+1):
        if kind=="power" and j>=4:
            vals.append((z*Q(2,3))**j)
        else:
            vals.append(2*x*vals[-1]-vals[-2])
    return vals

def residual_floor(z,sign):
    """Enclose sign * M * (z^2-1/4)^(3/2) from below."""
    c=(z*z-Q(1,4))**3
    d=1<<112
    n=math.isqrt((c.numerator*d*d)//c.denominator)
    require(Q(n*n,d*d)<=c<Q((n+1)**2,d*d),"sqrt enclosure")
    return sign*M*Q(n+(sign<0),d)

def reconstruct(row):
    k,kind,eps=row["k"],row["kind"],Q(1,10**row["digits"])
    a=row["a"]
    require(len(a)==k+1,"bad coefficient count")
    Z,S,V=[],[],[]
    for i,sign,*unused in row["support"]:
        require(type(i)==int and 0<=i<=DEN and sign in (-1,1),"bad atom")
        Z.append(Q(1,2)+Q(i,DEN))
        S.append(sign)
        V.append(readings(Z[-1],k,kind))
    A,b=[],[]
    for side in (1,-1):
        for j in range(4):
            A.append([(s==side)*v[j] for s,v in zip(S,V)])
            b.append(C[j])
    for j in range(4,k+1):
        if a[j]:
            A.append([s*v[j] for s,v in zip(S,V)])
            b.append(2*eps*(1 if a[j]>0 else -1))
    W=exact_solve(A,b)
    require(min(W)>=0,"negative mass")
    for side in (1,-1):
        for j,c in enumerate(C):
            require(sum(w*v[j] for w,s,v in zip(W,S,V) if s==side)==c,"wrong prior")
    return list(zip(Z,S,W)),V

def lower(row):
    atoms,V=reconstruct(row)
    eps=Q(1,10**row["digits"])
    for j in range(4,row["k"]+1):
        gap=sum(s*w*v[j] for (z,s,w),v in zip(atoms,V))
        require(abs(gap)<=2*eps,"disjoint error intervals")
    return sum(w*residual_floor(z,s) for z,s,w in atoms)/2

def envelopes(p,h):
    """t=z-1/2 in [0,1], (M g)^2=M^2(t+t^2)^3."""
    U=add(p,h)
    L=add(p,scale(h,-1))
    cube=scale([0,0,0,1,3,3,1],M*M)
    stats=[certify([bern(U)]),certify([bern(add(mul(U,U),scale(cube,-1)))]),
           certify([bern(scale(L,-1)),bern(add(cube,scale(mul(L,L),-1)))])]
    return sum(n for n,d in stats),max(d for n,d in stats)

def upper(row,lo):
    k,kind,eps=row["k"],row["kind"],Q(1,10**row["digits"])
    a=list(map(Q,row["a"]))
    h=list(map(Q,row["h"]))
    T=cheb(k)
    if kind=="power":
        T=T[:4]+[[Q(math.comb(j,r)*2**r,3**j) for r in range(j+1)] for j in range(4,k+1)]
    p=lincomb(a,T)
    H=lincomb(h,T[:4])
    val=sum(x*y for x,y in zip(C,h))+eps*sum(map(abs,a[4:]))
    # This margin is checked on the full interval, never presumed sufficient.
    for n in (1000000,100000,10000,1000):
        delta=Q(math.ceil(lo*2**66/n),2**66)
        try:
            count,depth=envelopes(p,add(H,[delta]))
            return val+delta,count,depth
        except ValueError as exc:
            if str(exc) not in ("invalid envelope","unresolved subinterval"):
                raise
    raise ValueError("invalid envelope at all safety margins")

def main():
    rows=json.loads((ROOT/"candidates.json").read_text(encoding="utf-8"))
    todo={(k,d,b) for k in (4,8,16,32) for d in (3,4,6) for b in ("cheb","power")}
    data=[]
    for row in rows:
        k,d,b=row["k"],row["digits"],row["kind"]
        todo.remove((k,d,b))
        lo=lower(row)
        hi,count,depth=upper(row,lo)
        require(0<lo<=hi<lo*Q(1001,1000),"bound gap")
        data.append([k,str(Q(1,10**d)),b,out(lo*10**6,False,9),out(hi*10**6,True,9),
                     out(hi/lo-1,True,10),count,depth])
        print(*data[-1],flush=True)
    require(not todo,"missing cases")
    with (ROOT/"verified.csv").open("w",encoding="utf8",newline="") as f:
        w=csv.writer(f,lineterminator="\n")
        w.writerow(["k","epsilon","basis","lower_ppm","upper_ppm","rel_gap_upper","leaves","depth"])
        w.writerows(data)
    print("PASS",len(rows),"exact finite pairs and continuous dual bounds")

if __name__=="__main__":
    main()
