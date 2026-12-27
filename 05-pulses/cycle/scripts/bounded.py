"""Minimax thermometer design with a calibrated linear drift cap.

Each candidate for a nontrivial odd record is checked twice using only
fractions. The upper check subdivides one polynomial on [0,1]. The
lower check runs two actual cold-start recurrences with a common record.
No trust in the nonlinear solver or the proposed active constraints is
required. Use --help for a measurement calculation.
"""
from fractions import Fraction as Q
from screen4 import screen4
from pathlib import Path
from functools import lru_cache
from math import prod
from argparse import ArgumentParser
from io import StringIO
import csv
import json
import mpmath as mp
from readout import coefficients, number, intensity
from drift import decimal, mpq, cheb, bound, need

HOME = Path(__file__).resolve().parents[1]
PREC = 10**13
ROUND = 10**26


def U(n,x):
    """U_(n-1)(x), n >= 1. Returns an integer for integer x."""
    a,b = 0,1
    for _ in range(1,n):
        a,b = b,2*x*b-a
    return b


def threshold(n,L):
    if n<3 or not n%2 or L<=0:
        raise ValueError("Threshold requires odd n>=3 and L>0")
    k,C = Q(U(n,3),n),sum(coefficients(n))
    return L*k/(C-1-2*k)


def tie(n,d,L):
    """Equal endpoint values. Returns cosines and supporting slope."""
    phi=mp.pi/n
    def evaluate(a):
        A,B=mp.cos(a),mp.cos(phi-a)
        x=2*A+B
        j=(L+2*d*(1-mp.cos(n*a)))/(mp.chebyt(n,x)-1)
        v=j*U(n,x)
        return (v*(U(n,A)-2*U(n,B))-2*d*U(n,A)*U(n,B), A, B, v)
    if not d:
        a=mp.atan(mp.sin(phi)/(2+mp.cos(phi)))
    else:
        lo,hi=mp.mpf(0),phi
        for _ in range(180):
            a=(lo+hi)/2
            if evaluate(a)[0]>0:lo=a
            else:hi=a
    _,A,B,v=evaluate(a)
    return A,B,v/U(n,B)


def active(n,d,L,M):
    """Suggest cosines of two endpoint angles. No result is accepted here.

    The two interior multiplier equalities imply
       (M-2d) U_(n-1)(A) = 2 M U_(n-1)(B).
    At the fast endpoint A=1 the left multiplier may have slack.
    """
    f=mp.pi/n
    one=mp.mpf(1)
    A,B,m=tie(n,d,L)
    if M>=m:
        return A,B,m,"tied"
    ratio=2*M/(M-2*d) if M>2*d else None
    if ratio:
        alpha=mp.atan(mp.sin(f)/(ratio+mp.cos(f)))
        baseA,baseB=mp.cos(alpha),mp.cos(f-alpha)
    else:
        baseA,baseB=one,mp.cos(f)
    def left(B,k):
        if not ratio or ratio*U(n,B)>=n:return one
        a,b=baseA,one
        target=ratio*U(n,B)
        for _ in range(k):
            c=(a+b)/2
            if U(n,c)<target:a=c
            else:b=c
        return (a+b)/2
    def equation(A,B):
        b,c=mp.chebyt(n,A),-mp.chebyt(n,B)
        x=2*A+B
        j=(L+2*d*(1-b)+M*(b-c))/(mp.chebyt(n,x)-1)
        return M*U(n,B)-j*U(n,x)
    def bisect(k):
        x,y=baseB,one
        for _ in range(k):
            z=(x+y)/2
            v=left(z,k)
            if equation(v,z)<0:x=z
            else:y=z
        return v,z
    A,B=bisect(44)
    try:
        if A==one:
            B=mp.findroot(lambda b:equation(one,b),B)
        else:
            A,B=mp.findroot((equation,lambda a,b: U(n,a)-ratio*U(n,b)),(A,B))
        if not (baseA<=A<=1 and baseB<=B<=1):raise ValueError("outside face")
    except (ValueError,ZeroDivisionError,TypeError):
        A,B=bisect(138)
    return A,B,M,"fast" if A==one else "interior"


def propose(n,d,L,M):
    """Parameters are Fractions. Store the actual rational implementation."""
    need(n>=3 and n%2 and L>0 and d>=0 and M>=0,"proposal")
    with mp.workdps(86):
        D,W,R=map(mpq,(d,L,M))
        if M<=threshold(n,L):
            A=B=mp.mpf(1)
            m,tag=R,"ordinary"
        else:
            A,B,m,tag=active(n,D,W,R)
        poly=cheb(n,A,A+B)
        b,c=poly[0],-mp.chebyt(n,B)
        C=sum(poly)
        H=2*D*(C-b)+R*(b-c)
        risk=(W+H)/(C*W+H)
        J=(W+2*D*(1-b)+R*(b-c))/(C-1)
        def rnd(x):
            return Q(int(mp.nint(x*ROUND)),ROUND)
        if tag=="ordinary":
            p=coefficients(n)
            C0=sum(p)
            h=2*d*(C0-1)+2*M
            co=[v*L/(L*C0+h) for v in p[1:]]
            # A strictly positive rational margin lets finite Bernstein
            # subdivision prove the band even at an irrational extremum.
            r0=(L+h)/(L*C0+h)
            up=r0+min(Q(1,10**16),(1-r0)/2)
        else:
            co=[rnd(x*W/(C*W+H)) for x in poly[1:]]
            if tag=="tied":
                i=max(range(n),key=co.__getitem__)
                co[i]-=(-1)**i*sum((-1)**k*x for k,x in enumerate(co))
            up=Q(int(mp.ceil(risk*PREC))+1,PREC)
        u=[Q(1,ROUND)]+[rnd((A-mp.cos(i*mp.pi/n))/(A+B)) for i in range(1,n)]+[1-Q(1,ROUND)]
        # Positive scale and signed slopes for the exact lower construction.
        return dict(n=n,delta=str(d),floor=str(L),cap=str(M),proposal=tag,
                    b_approx=mp.nstr(b,18),c_approx=mp.nstr(c,18),
                    coeff=list(map(str,co)),upper=str(up),sites=list(map(str,u)),
                    j=str(rnd(J)),m=str(M if tag!="tied" else min(M,rnd(m))))


def reconstruct(u,d,L,M,j,m):
    """Rational poles, TV split, optional shared pole, direct propagation."""
    n=len(u)-1
    need(0<=m<=M and j>0 and all(0<x<1 for x in u) and
         all(a<b for a,b in zip(u,u[1:])),"invalid physical data")
    def basis(t,i):
        return prod((t+v)/(v-u[i]) for k,v in enumerate(u) if i!=k)
    w=[2*j*basis(1,i)+(4*d-2*m)*basis(0,i)+2*m*basis(-1,i) for i in range(n+1)]
    need(sum(w)==2*j+4*d,"mass")
    shared=max(Q(0),L+sum(x for x in w if x<0))
    poles=u+[Q(1,2)]
    def propagate(sign):
        amp=[max(Q(0),sign*x) for x in w]+[shared]
        gain=[v*(1+p)/(1-p) for v,p in zip(amp,poles)]
        state=[Q(0)]*len(amp)
        base=-2*d if sign==1 else Q(0)
        data=[base]
        for k in range(n):
            state=[a*x+(1-k%2)*(1-a)*r for a,x,r in zip(poles,state,gain)]
            data.append(sum(state)+base-sign*m*(k+1))
        return sum(r*(1-p)/(1+p) for p,r in zip(poles,gain)),data
    A,x=propagate(1)
    B,y=propagate(-1)
    trace=[(p+q)/2 for p,q in zip(x,y)]
    need(A>B>=L and A-B==2*j+4*d,"amplitude limits")
    need(all(abs(p-v)<=d and abs(q-v)<=d for p,q,v in zip(x,y,trace)),"shared trace")
    return (A-B)/(A+B)


def verify(obj):
    n=obj["n"]
    d,L,M,j,m,up=(Q(obj[k]) for k in ("delta","floor","cap","j","m","upper"))
    u=list(map(Q,obj["sites"]))
    c=list(map(Q,obj["coeff"]))
    need(n%2==1 and n>=3 and len(u)==n+1 and len(c)==n and min(c)>0 and
         min(d,M)>=0 and L>0 and 0<up<1,"measurement parameters")
    g=2*d*sum(c)+M*abs(sum((-1)**k*x for k,x in enumerate(c)))
    need(1+up-2*g/L>0,"positivity")
    panels=bound(c,1-up,1+up-2*g/L)
    lo=reconstruct(u,d,L,M,j,m)
    need(0<=up-lo<Q(3,PREC),"upper/lower separation")
    return dict(n=n,d=d,L=L,M=M,c=c,lo=lo,hi=up,g=g,panels=panels)


@lru_cache(maxsize=512)
def design(n,d,L,M):
    if not 1<=n<=16 or L<=0 or min(d,M)<0:
        raise ValueError("Supply 1 to 16 half-cycles, a positive floor and nonnegative tolerances")
    if n%2 and n>=3:return verify(propose(n,d,L,M))
    r,s,g=intensity(n,d+M/2 if n==1 else d,L)
    return dict(n=n,d=d,L=L,M=M,c=[s*x for x in coefficients(n)[1:]],lo=r,hi=r,g=g,panels=0)


def evaluate(values,delta,minimum,cap):
    t=list(map(number,values))
    d,L,M=map(number,(delta,minimum,cap))
    n=len(t)-1
    r=design(n,d,L,M)
    c,g,U=r["c"],r["g"],r["hi"]
    D=[(-1)**i*(b-a) for i,(a,b) in enumerate(zip(t,t[1:]))]
    estimate=sum(a*b for a,b in zip(c,D))+g
    low=max(L,(estimate-2*g)/(1+U-2*g/L))
    high=estimate/(1-U)
    flags=[]
    if n >= 4:
        failure = screen4(D[:4], d)
        if failure and failure != "increment order":
            flags.append(failure)
    if low>high:flags.append("empty interval")
    for j in range(2,n):
        for i in range(j%2,j,2):
            if (-1)**j*(D[j]-D[i])>=4*d:flags.append("increment order")
    if min(D)+M+2*d<=0:flags.append("nonpositive increment")
    return dict(n=n,q=estimate,interval=[low,high],risk=(r["lo"],U),c=c,offset=g,flags=sorted(set(flags)))


def make():
    proposals=[]
    rows=[]
    L=Q(20)
    for d in [Q(0),Q("0.1"),Q("0.5")]:
        for n in (3,5,7,9):
            cut=threshold(n,L)
            caps=sorted({Q(0),Q("0.1"),cut,cut*Q(11,10),cut*Q(3,2),2*cut,3*cut,5*cut,10*cut,20*cut})
            prev=Q(0)
            for M in caps:
                w=propose(n,d,L,M)
                try:a=verify(w)
                except ArithmeticError as e:raise ArithmeticError((n,d,M,w["proposal"])) from e
                proposals.append(w)
                need(a["hi"]>=prev,"monotone cap")
                prev=a["lo"]
                need((M<=cut)==(w["proposal"]=="ordinary"),"ordinary region")
                rows.append(dict(n=n,L_K=20,delta_K=decimal(d,1),cap_K=decimal(M,12),
                   cap_exact=str(M),ordinary_limit_K=decimal(cut),face=w["proposal"],
                   lower=decimal(a["lo"],14,-1),upper=decimal(a["hi"],14,1),
                   panels=a["panels"],b=w["b_approx"],c=w["c_approx"]))
    s=StringIO(newline="")
    tab=csv.DictWriter(s,fieldnames=list(rows[0]),lineterminator="\n")
    tab.writeheader()
    tab.writerows(rows)
    return {"bounded.csv":s.getvalue(),"bounded_certificates.json":json.dumps(proposals,indent=2)+"\n"}


def check(emit=False,strict=False):
    p=HOME/"results"
    if emit or strict:
        for name,content in make().items():
            f=p/name
            if emit:f.write_text(content,encoding="utf-8",newline="\n")
            need(f.read_text(encoding="utf-8")==content,"replay "+name)
    a=json.loads((p/"bounded_certificates.json").read_text(encoding="utf-8"))
    with (p/"bounded.csv").open(encoding="utf-8",newline="") as f:rows=list(csv.DictReader(f))
    need(len(a)==len(rows)==120,"record length")
    total=0
    for w,row in zip(a,rows):
        r=verify(w)
        need((r["n"],r["L"],r["d"],r["M"])==(int(row["n"]),Q(row["L_K"]),
             Q(row["delta_K"]),Q(row["cap_exact"])),"row")
        need(r["panels"]==int(row["panels"]) and Q(row["lower"])<=r["lo"]<=r["hi"]<=Q(row["upper"])
             and Q(row["upper"])-Q(row["lower"])<Q(3,PREC),"result consistency")
        total+=r["panels"]
    print(len(a),"bounded-drift certificates,",total,"Bernstein panels, exact thermal recurrences verified.")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--emit",action="store_true")
    p.add_argument("--strict",action="store_true",help="regenerate all proposals")
    p.add_argument("--delta",default="0")
    p.add_argument("--minimum",default="0")
    p.add_argument("--cap",default="0",help="maximum absolute drift per half-cycle")
    p.add_argument("--temperatures",nargs="+",help="baseline then switching temperatures")
    a=p.parse_args()
    if a.temperatures:
        try:ans=evaluate(a.temperatures,a.delta,a.minimum,a.cap)
        except (ValueError,ArithmeticError) as e:p.error(str(e))
        if ans["flags"]:p.error("Necessary test failed: "+", ".join(ans["flags"]))
        fmt=lambda x:[decimal(x[0],12,-1),decimal(x[1],12,1)]
        print(json.dumps(dict(half_cycles=ans["n"],estimate_K=decimal(ans["q"]),
             guaranteed_K=fmt(ans["interval"]),minimax_relative_enclosure=fmt(ans["risk"]),
             exact_coefficients=list(map(str,ans["c"])),exact_intercept=str(ans["offset"]),
             scope="Bounded linear readout trend, equal half-cycles, exact cold start. Necessary tests only."),
             indent=2))
    else:check(a.emit,a.strict)
