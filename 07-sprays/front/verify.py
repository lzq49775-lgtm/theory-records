"""Exact arithmetic verification of primal and continuum dual certificates. Python stdlib only."""
import csv, json, math
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
from math import comb

ROOT = Path(__file__).resolve().parent
def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def solve_rows(A,b):
    """Small exact dense solve, dimension 2 or 4."""
    m=len(b)
    B=[list(r)+[t] for r,t in zip(A,b)]
    for j in range(m):
        i=next(i for i in range(j,m) if B[i][j])
        B[i],B[j]=B[j],B[i]
        B[j]=[Q(x,B[j][j]) for x in B[j]]
        for i in range(m):
            if i!=j:
                B[i]=[u-B[i][j]*v for u,v in zip(B[i],B[j])]
    return [r[-1] for r in B]

def equalities(z,four):
    return [Q(1),z,z*z,z**3] if four else [z**3,z*z*(1-z)]

def info(four):
    return [Q(29,18),Q(7,6),Q(1),Q(1)] if four else [Q(1),Q(0)]

def g2(z,s):
    return max(z*z-s*s,Q(0))**3

def lower(row):
    """Recover exact signed and total weights on the proposed rational support."""
    k,b,four=row["k"],row["b"],row["prefix"]
    s=Q(1,2)+Q(b,4*k*k)
    groups=defaultdict(set)
    for i,sgn in row["support"]:
        require(type(i)==int and 0<=i<=row["denom"] and sgn in (1,-1),'bad node')
        groups[Q(1,2)+Q(i,row["denom"])].add(sgn)
    Z=list(groups)
    shared=[z for z in Z if len(groups[z])==2]
    m=len(Z)-k-1
    target=info(four)
    require(m>0 and m+len(shared)==len(target),'invalid number of atoms')
    # Barycentric nullspace eliminates the first k+1 signed equations.
    net={z:[z**p/math.prod(z-y for y in Z if y!=z) for p in range(m)]
            +[Q(0)]*len(shared) for z in Z}
    total={}
    for z in Z:
        if z in shared:
            total[z]=[Q(0)]*m+[Q(z==v) for v in shared]
        else:
            total[z]=[next(iter(groups[z]))*a for a in net[z]]
    r=len(target)
    A=[[sum(equalities(z,four)[i]*total[z][j] for z in Z) for j in range(r)] for i in range(r)]
    coeff=solve_rows(A,target)
    def evalrow(L):
        return sum(x*y for x,y in zip(L,coeff))
    pos={z:evalrow(total[z])+evalrow(net[z]) for z in Z}
    neg={z:evalrow(total[z])-evalrow(net[z]) for z in Z}
    # These are the two number measures, each with third moment exactly one.
    for measure in (pos,neg):
        require(min(measure.values())>=0,'negative mass')
        for j,t in enumerate(target):
            require(sum(w*equalities(z,four)[j] for z,w in measure.items())==t,'incorrect prefix')
    require(all(sum((pos[z]-neg[z])*z**j for z in Z)==0 for j in range(k+1)),'moment mismatch')
    # Round each sqrt downward for a positive coefficient, upward for a negative one.
    D=1<<96
    value=Q(0)
    for z in Z:
        weight=(pos[z]-neg[z])/2
        a=g2(z,s)
        floor=math.isqrt((a.numerator*D*D)//a.denominator)
        require(Q(floor**2,D*D)<=a<Q((floor+1)**2,D*D),'sqrt interval')
        value+=weight*Q(floor+int(weight<0),D)
    require(value>0,'nonpositive lower bound')
    return value

def add(*polys):
    out=[0]*max(map(len,polys))
    for p in polys:
        for j,v in enumerate(p):
            out[j]+=v
    return out

def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            out[i+j]+=v*w
    return out

def scale(q,factor):
    return [factor*x for x in q]

def lincomb(c,V):
    require(len(c)==len(V),'coefficient count')
    return add(*(scale(p,x) for x,p in zip(c,V)))

def integer_poly(c):
    D=math.lcm(*(Q(x).denominator for x in c))
    return [int(x*D) for x in c]

@lru_cache(None)
def cheb(k):
    # The polynomial coordinate is t=z-1/2, with -1+2t in [-1,1].
    T=[[1],[-1,2]]
    for j in range(2,k+1):
        T.append(add(mul([-2,4],T[-1]),scale(T[-2],-1)))
    return T

def bern(p):
    """Bernstein coefficients on [0,1] multiplied by a common positive integer."""
    c=integer_poly(p)
    n=len(c)-1
    D=math.lcm(*(comb(n,j) for j in range(n+1)))
    a=[v*(D//comb(n,j)) for j,v in enumerate(c)]
    return [sum(a[j]*comb(i,j) for j in range(i+1)) for i in range(n+1)]

def split(c,t=Q(1,2)):
    """de Casteljau, exact, two children independently scaled by positive constants."""
    u,v=t.numerator,t.denominator
    L,R=[],[]
    while c:
        L.append(c[0]*v**(len(c)-1))
        R.append(c[-1]*v**(len(c)-1))
        c=[(v-u)*x+u*y for x,y in zip(c,c[1:])]
    return L,R[::-1]

def certify(polys,depth=0):
    """On each subinterval at least one polynomial in the tuple must be nonnegative."""
    if any(min(p)>=0 for p in polys):
        return 1,depth
    require(not all(p[0]<0 for p in polys) and not all(p[-1]<0 for p in polys),'invalid envelope')
    require(depth<36,'unresolved subinterval')
    children=[split(p) for p in polys]
    L,a=certify([c[0] for c in children],depth+1)
    R,b=certify([c[1] for c in children],depth+1)
    return L+R,max(a,b)

def upper(row,lo):
    k,b,four=row['k'],row['b'],row['prefix']
    s=Q(1,2)+Q(b,4*k*k)
    t=s-Q(1,2)
    require(0<s<1,'out of certified model range')
    z=[Q(1,2),Q(1)]
    z2=mul(z,z)
    z3=mul(z,z2)
    phi=[ [Q(1)],z,z2,z3 ] if four else [z3,add(z2,scale(z3,-1))]
    # Binary floating point inputs are interpreted as exact dyadic rationals.
    p=lincomb([Q(a) for a in row['p']],cheb(k))
    h=[Q(a) for a in row['h']]
    obj=sum(x*y for x,y in zip(h,info(four)))
    # Add an absolute margin equal to 1/20000 of the outward lower certificate,
    # rounded up in units of 2^-68. The check below validates sufficiency.
    delta=Q(math.ceil(lo*(1<<68)/20000),1<<68)
    H=add(lincomb(h,phi),scale(z3,delta))
    U=add(p,H)
    L=add(p,scale(H,-1))
    q=add(z2,[-s*s])
    cube=mul(q,mul(q,q))
    stats=[]
    # Dry part: U>=0>=L. Wet part: U>=0 and U^2>=q^3, and L<=0 or L^2<=q^3.
    stats.append(certify([bern(U)]))
    def sides(c):
        return split(bern(c),t) if t>0 else (None,bern(c))
    dry,wet=sides(scale(L,-1))
    if dry is not None:
        stats.append(certify([dry]))
    stats.append(certify([sides(add(mul(U,U),scale(cube,-1)))[1]]))
    stats.append(certify([wet,sides(add(cube,scale(mul(L,L),-1)))[1]]))
    return obj+delta,sum(a for a,b in stats),max(b for a,b in stats)

def out(x,up=False,digits=16):
    # Directed decimal printing, without converting a bound to float.
    D=10**digits
    n=math.ceil(x*D) if up else math.floor(x*D)
    return f"{n//D}.{n%D:0{digits}d}"

def main():
    rows=json.loads((ROOT/'candidates.json').read_text(encoding='utf8'))
    todo={(k,b,p) for k in (4,8,16,32) for b in (-4,0,4,16) for p in (False,True)}
    data=[]
    for row in rows:
        k,b,four=row['k'],row['b'],row['prefix']
        todo.remove((k,b,four))
        lo=lower(row)
        hi,count,depth=upper(row,lo)
        require(lo<=hi<lo*Q(1001,1000),'certificate width')
        factor=k**3*(8 if four else 4)
        data.append([k,b,'four' if four else 'D',str(Q(1,2)+Q(b,4*k*k)),out(lo),out(hi,True),
                     out(factor*lo),out(factor*hi,True),out((hi-lo)/lo,True),count,depth])
        print(*data[-1],flush=True)
    require(not todo,'missing cases')
    with (ROOT/'verified.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['k','b','prefix','front','R_lo','R_hi','scaled_lo','scaled_hi','relative_gap_upper','leaves','depth'])
        w.writerows(data)
    print('PASS',len(data),'exact matched pairs and continuous envelopes')

if __name__=='__main__':
    main()
