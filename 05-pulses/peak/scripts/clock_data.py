"""Design at d=1/2 on ticks 1..20. Numerical search ONLY proposes sites.

All certificates use nonnegative integer arithmetic. The input to Lean
is rebuilt without the LP. The --propose option writes a separate site
file to inspect or compare. Each interior site describes y=x^(1/20).
"""
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
import argparse
import json
import mpmath as mp

ROOT=Path(__file__).resolve().parents[1]
SITES=ROOT/"data/clock_sites.json"
S=10**18
WIN=[(11,12),(10,14),(9,17),(8,20)]
LIMIT=[S//250,S//100,S//100,S//100]
GAP=30000                         # 3e-14 on the scale S
SIDE=[(18*S//10000,195*S//10000),(245*S//100000,12946*S//1000000)]


def require(x,where):
    if not x:raise ValueError(where)


def dec(z):
    return f"{z//S}.{z%S:018d}".rstrip("0").rstrip(".") or "0"


def propose(path):
    import numpy as np
    from scipy.optimize import linprog
    y=np.r_[0,np.linspace(.22,1,1201)[1:]]
    K=1/(1+y**10)
    N=len(K)
    out=[]
    for i,j in combinations(range(1,21),2):
        A=np.c_[y**0,-y**i,y**j]
        L=np.c_[np.vstack((A,-A)),-np.ones(2*N)]
        lp=linprog([0,0,0,1],A_ub=L,b_ub=np.r_[K,-K],bounds=(None,None),
                   method="highs",options={"primal_feasibility_tolerance":1e-10,
                                          "dual_feasibility_tolerance":1e-10})
        require(lp.success,(i,j))
        du=lp.ineqlin.marginals[:N]-lp.ineqlin.marginals[N:]
        nodes=[round(10**6*float(u))*(1 if w>0 else -1) if u else (1 if w>0 else -1)
               for u,w in zip(y,du) if abs(w)>1e-8]
        require(len(nodes)==4 and sum(z>0 for z in nodes)==2,(i,j,nodes))
        signs=[-1 if lp.x[1]>0 else 1,1 if lp.x[2]>0 else -1]
        out.append([i,j,*signs,*nodes])
    path.write_text(json.dumps(out,separators=(",",":")).replace("],[","],\n[")+"\n",
                    encoding="utf-8",newline="\n")


def refine(i,j,sites):
    """Stationary four-contact fit in the span of 1,y^i,y^j."""
    ys=[mp.mpf(abs(z))/10**6 for z in sites]
    signs=[1 if z>0 else -1 for z in sites]
    inside=[k for k,z in enumerate(sites) if abs(z) not in (1,10**6)]
    for k in range(4):
        if abs(sites[k])==1:ys[k]=mp.mpf(0)
    K=lambda t:1/(1+t**10)
    init=list(mp.lu_solve(mp.matrix([[1,-t**i,t**j,s] for t,s in zip(ys,signs)]),
                          mp.matrix([K(t) for t in ys])))
    def f(a,b,c,r,*zs):
        yy=ys[:]
        for k,z in zip(inside,zs):yy[k]=z
        return [K(t)-a+b*t**i-c*t**j-s*r for t,s in zip(yy,signs)]+[
            -10*t**9*K(t)**2+b*i*t**(i-1)-c*j*t**(j-1) for t in zs]
    a,b,c,r,*zs=mp.findroot(f,tuple(init+[ys[k] for k in inside]),tol=mp.mpf("1e-67"))
    for k,z in zip(inside,zs):ys[k]=z
    require(min(a,b,c,r)>0 and all(0<t<1 for t in zs),(i,j))
    nodes=[max(1,min(S-1,int(mp.nint(t*S))))*u for t,u in zip(ys,signs)]
    A,B,C=[int(mp.nint(z*10**15))*1000 for z in [a,b,c]]
    U=(int(mp.floor(r*10**14))+2)*10000
    return nodes,(A-B+C,B,C,U)


def weights(i,j,s,t,points,e):
    a,b,c,d=points
    def row(k,sign):
        # Signed moment difference is sign * 2e/S.
        return b**k-a**k,c**k-d**k,c**k-a**k+sign*2*e*S**(k-1)
    u,v,w=row(i,s)
    h,m,n=row(j,t)
    det=u*m-v*h
    p,q=F(w*m-v*n,det),F(u*n-w*h,det)
    if not 0<=p<=1 or not 0<=q<=1:return
    D=lcm(p.denominator,q.denominator)
    P,Q=int(D*p),int(D*q)
    return D,P,Q


def gap(points,wp):
    a,b,c,d=points
    D,P,Q=wp
    K=lambda z:F(S**10,S**10+z**10)
    return ((D-P)*K(a)+P*K(b)-(D-Q)*K(c)-Q*K(d))/(2*D)


def check(i,j,points,wp,e,L):
    a,b,c,d=points
    D,P,Q=wp
    require(min(points)>0 and max(points)<S and D>0 and 0<=P<=D and 0<=Q<=D,(i,j))
    for k in (i,j):
        u=(D-P)*a**k+P*b**k
        v=(D-Q)*c**k+Q*d**k
        require(abs(u-v)*S<=2*e*D*S**k,(i,j,k,e))
    require(S*gap(points,wp)>=L,(i,j,e,L,float(gap(points,wp))))


def records(path=SITES):
    mp.mp.dps=84
    rows=json.loads(path.read_text(encoding="utf-8"))
    require([tuple(x[:2]) for x in rows]==list(combinations(range(1,21),2)),"tick coverage")
    out=[]
    for i,j,s,t,*sites in rows:
        if (i,j) in WIN:
            nodes,coeff=refine(i,j,sites)
        else:
            nodes=[min(999999,abs(u))*(S//10**6)*(1 if u>0 else -1) for u in sites]
            coeff=None
        points=[u for u in nodes if u>0]+[-u for u in nodes if u<0]
        wp=weights(i,j,s,t,points,0)
        require(wp,(i,j,"at zero"))
        lo=int(S*gap(points,wp))
        end=S//100
        if coeff:
            k=WIN.index((i,j))
            end=LIMIT[k]
            A,B,C,U=coeff
            L=U-GAP
            T=L+((B+C)*end)//S
            require((B+C)*end%S==0,(i,j))
            alt=weights(i,j,s,t,points,end)
            code=k
        elif lo>=SIDE[1][1]:
            L,T=SIDE[1]
            alt=wp
            code=6
        else:
            candidates=[w for a in range(20,-1,-1)
                        if (w:=weights(i,j,s,t,points,end*a//20))]
            alt=max(candidates,key=lambda w:gap(points,w))
            hi=int(S*gap(points,alt))
            choices=[k for k,(l,h) in enumerate(SIDE) if lo>=l and hi>=h]
            require(choices,(i,j,"secondary",lo,hi))
            code=4+choices[0]
            L,T=SIDE[code-4]
        check(i,j,points,wp,0,L if code!=6 else T)
        check(i,j,points,alt,end,T)
        out.append(dict(i=i,j=j,points=points,wp=wp,alt=alt,code=code,
                        l=L,r=T,end=end,coeff=coeff))
    return out


def winners(rows):
    return sorted([x for x in rows if x["code"]<4],key=lambda x:x["code"])


def switches(best):
    cross=[]
    for x,z in zip(best,best[1:]):
        _,b,c,u=x["coeff"]
        _,B,C,v=z["coeff"]
        diff=b+c-B-C
        require(diff>0 and v>u,"order")
        l=S*(v-u-GAP)//diff
        h=S*(v-u+GAP)//diff+1
        cross.append((l,h))
    require(0<cross[0][0]<cross[0][1]<cross[1][0]<cross[1][1]<
            cross[2][0]<cross[2][1]<S//100,"crossing brackets")
    return cross


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--propose",type=Path,help="write proposed support sites")
    a=ap.parse_args()
    if a.propose:propose(a.propose)
    rows=records(a.propose or SITES)
    print("Groups",[sum(x["code"]==k for x in rows) for k in range(7)])
    best=winners(rows)
    for x in best:
        print(x["i"],x["j"],[dec(y) for y in x["coeff"]],"gain",dec(sum(x["coeff"][1:3])))
    print("Switches",[[dec(z) for z in r] for r in switches(best)])
