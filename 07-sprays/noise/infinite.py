"""Exact all-order lower bounds for power moments, Chebyshev coefficient identity."""
import json
from fractions import Fraction as Q
from verify import ROOT,C,exact_solve,readings,residual_floor,require,out

def all_power(row):
    # Nodes in thousandths, weights in units of 1e-16. Repair four on each side.
    eps=Q(1,10**row["digits"])
    atoms=[]
    for s,key in ((1,"plus"),(-1,"minus")):
        Z,W=[],[]
        for i,j in row[key]:
            require(type(i)==type(j)==int and 500<=i<=1400,"bad support")
            Z.append(Q(i,1000))
            W.append(Q(j,10**16))
        B=[list(col) for col in zip(*(readings(z,4,"power")[:4] for z in Z))]
        b=[v-sum(x*w for x,w in zip(r[4:],W[4:])) for v,r in zip(C,B)]
        W[:4]=exact_solve([r[:4] for r in B],b)
        require(min(W)>=0,"negative mass")
        require([sum(x*w for x,w in zip(r,W)) for r in B]==C,"wrong prior")
        atoms.extend((z,s,w) for z,w in zip(Z,W))
    # For every j>N both expectations lie in [0,(14/15)^j].
    N=3
    while Q(14,15)**(N+1)>2*eps:
        N+=1
    require(Q(14,15)**(N+1)<=2*eps,"tail")
    max_ratio=Q(0)
    for j in range(4,N+1):
        gap=sum(w*s*(z*Q(2,3))**j for z,s,w in atoms)
        max_ratio=max(max_ratio,abs(gap)/(2*eps))
    require(max_ratio<=1,"incompatible readings")
    lo=sum(w*residual_floor(z,s) for z,s,w in atoms)/2
    require(lo>0,"trivial pair")
    return lo,N,max_ratio,len(atoms)

def integral():
    # Each pair (a,b) denotes a + b*pi.  J_n=int_0^(pi/4) sin^(2n)(x) dx.
    from polynomial import add,mul,scale
    J=[(Q(0),Q(1,4))]
    for n in range(1,7):
        a,b=J[-1]
        J.append((((2*n-1)*a-Q(1,2**n))/(2*n),(2*n-1)*b/(2*n)))
    # x=1-4q, q=sin^2(phi). D_3(x)=1+2 sum (-1)^j T_j(x).
    x=[1,-4]
    T=[[1],x]
    for j in (2,3):
        T.append(add(scale(mul(x,T[-1]),2),scale(T[-2],-1)))
    D=add(T[0],scale(T[1],-2),scale(T[2],2),scale(T[3],-2))
    p=scale(mul(D,mul([1,-2],[1,-2,1])),Q(-116,9))
    require(len(p)==len(J),"integral order")
    result=tuple(sum(u*v[j] for u,v in zip(p,J)) for j in (0,1))
    require(result==(Q(-1363,270),Q(29,18)),"integral identity")
    # Machin's formula and alternating-series bounds on arctan(1/q).
    def atan(q,n):
        return sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))
    low=16*atan(5,20)-4*atan(239,21)
    high=16*atan(5,21)-4*atan(239,20)
    a,b=result
    return b+a/low,b+a/high

def main():
    low,high=integral()
    print("A in ["+out(low,False,17)+", "+out(high,True,17)+"]")
    rows=json.loads((ROOT/"pairs.json").read_text(encoding="utf-8"))
    todo={3,4,6,9}
    for row in rows:
        digits=row["digits"]
        todo.remove(digits)
        lo,N,ratio,n=all_power(row)
        print("epsilon=1e-"+str(digits),"lower_ppm",out(lo*10**6,False,9),
              "checked_through",N,"max_finite_ratio",out(ratio,True,8),"atoms",n)
    require(not todo,"missing cases")
    print("PASS",len(rows),"pairs for all power moments and closed-form integral")

if __name__=="__main__":
    main()
