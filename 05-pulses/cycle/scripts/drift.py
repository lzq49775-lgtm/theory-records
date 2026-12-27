"""Finite precision companion to the Lean affine-drift recovery theorem.

All measurement bounds use exact rationals. High precision root estimates
only propose odd-length weights and support points. A second calculation
certifies the proposed rule and a lower bound without trigonometric calls.
"""
from fractions import Fraction as Q
from screen4 import screen4
from math import comb, prod
from pathlib import Path
from functools import lru_cache
from argparse import ArgumentParser
import csv, json, io
import mpmath as mp
from readout import coefficients,intensity,number

HOME = Path(__file__).resolve().parents[1]
PREC = 10**13
ROUND = 10**24


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def decimal(x,places=12,side=0):
    """Fixed decimal with directed rounding for enclosures."""
    y = Q(x)*10**places
    a = y.__ceil__() if side>0 else y.__floor__() if side<0 else round(y)
    s = str(abs(a)).zfill(places+1)
    return ("-" if a<0 else "")+s[:-places]+"."+s[-places:]


def mpq(x):
    return mp.mpf(x.numerator)/x.denominator


def cheb(n,A,B):
    """T_n(A+Bz) in increasing powers, with the constant coefficient."""
    p,q=[mp.mpf(1)],[A,B]
    for _ in range(1,n):
        p,q=q,[2*A*r+2*B*s-v for r,s,v in zip(q+[0],[0]+q,p+[0,0])]
    return q


def propose(n,d,L):
    """Odd n only. Choose an interior angle, perturb to the feasible side."""
    with mp.workdps(105):
        f = mp.pi/n
        theta = [mp.cos(i*f) for i in range(1,n)]
        def contact(a):
            A,B=mp.cos(a),mp.cos(f-a)
            b=mp.cos(n*a)
            C=mp.chebyt(n,2*A+B)
            u=[(A-c)/(A+B) for c in theta]
            p=prod(1+x for x in u)
            v=prod(1-x for x in u)
            g=prod(u)
            h=p*(g-2*v)*(mpq(L)+2*mpq(d)*(1-b))-2*mpq(d)*(C-1)*v*g
            return h,A,B,u
        if not d:
            a = mp.atan(mp.sin(f)/(2+mp.cos(f)))
        else:
            lo,hi=mp.mpf(0),f
            for _ in range(244):
                z=(lo+hi)/2
                if contact(z)[0]>0:
                    lo=z
                else:
                    hi=z
            a=(lo+hi)/2
        _,A,B,u=contact(a)
        poly=cheb(n,A,A+B)
        C,b=sum(poly),poly[0]
        G=2*mpq(d)*(C-b)
        exact=(mpq(L)+G)/(C*mpq(L)+G)
        ideal=mp.chebyt(n,mp.sqrt(5+4*mp.cos(f)))
        if not d:
            need(abs(C-ideal)<mp.mpf("1e-83"),"closed form")
        need(abs(mp.polyval(poly[::-1],-1)-b)<mp.mpf("1e-82"),"endpoint tie")
        c=[int(mp.nint(x*mpq(L)*ROUND/(C*mpq(L)+G))) for x in poly[1:]]
        j=max(range(n),key=c.__getitem__)
        c[j]-=(-1)**j*sum((-1)**k*x for k,x in enumerate(c))
        coeff=[Q(x,ROUND) for x in c]
        # Adjust the last rational odds so the two endpoint multipliers cancel
        # exactly when d = 0. Otherwise select a nearby one-sided proposal.
        def round_sites(x):
            U=[Q(int(mp.nint(s*ROUND)),ROUND) for s in x]
            if not d:
                ratio=2/prod(s/(1-s) for s in U[:-1])
                U[-1]=ratio/(1+ratio)
            return U
        U=round_sites(u)
        if d:
            for k in (21,20,19,18,17,16,15,14):
                if feasible(U,d,L):break
                U=round_sites(contact(a+mp.mpf(10)**(-k))[3])
            if not feasible(U,d,L):
                ratio=2/prod(s/(1-s) for s in U[:-1])
                U[-1]=ratio/(1+ratio)
        return dict(n=n,delta=str(d),minimum=str(L),coeff=[str(x) for x in coeff],
                    sites=[str(x) for x in U],upper=str(Q(int(mp.ceil(exact*PREC))+1,PREC)),
                    angle_rad_approx=mp.nstr(a,21))


def lagrange(U):
    z=[Q(0)]+[-x for x in U]+[Q(-1)]
    return [prod((1-c)/(x-c) for j,c in enumerate(z) if i!=j) for i,x in enumerate(z)]


def feasible(U,d,L):
    w=lagrange(U)
    b=sum(-x for x in w[1:-1] if x<0)
    return abs(w[0]+w[-1])*L<=4*d*b


def pair(U,d,L):
    """Construct an exact overlap in the original temperature coordinates."""
    n=len(U)+1
    need(all(y>x for x,y in zip([Q(0)]+U,U+[Q(1)])),"nonphysical node")
    w=lagrange(U)
    need(all((-1)**j*v>0 for j,v in enumerate(w)),"interpolation signs")
    stretch=L/sum(-x for x in w[1:-1] if x<0)
    excess=-(w[0]+w[-1])*stretch
    need(abs(excess)<=4*d,"thermometer mismatch")
    # Physical gains are W_i*(1+u_i)/(1-u_i). Propagate the two experiments
    # independently, applying an affine sensor trend to the larger system.
    def predict(sign):
        swings=[max(Q(0),sign*x)*stretch for x in w[1:-1]]
        inc=[v*(1+u) for u,v in zip(U,swings)]
        hidden=[Q(0)]*len(U)
        data=[Q(0)]
        for k in range(n):
            hidden=[u*v+(1-k%2)*s for u,v,s in zip(U,hidden,inc)]
            data.append(sum(hidden))
        if sign==1:
            data=[v-excess/2+stretch*w[-1]*k for k,v in enumerate(data)]
        return sum(swings),data
    A,x=predict(1)
    B,y=predict(-1)
    need(A>B==L,"test-system scale")
    need(all(abs(r-s)<=2*d for r,s in zip(x,y)),"no common trace")
    # The midpoint of x and y is an admissible record for both networks.
    return (A-B)/(A+B)


def bernstein(c):
    """Exact Bernstein coefficients for sum c_k*(1-(-u)^k) on [0,1]."""
    n=len(c)
    p=[sum(c)]+[v*(-1)**i for i,v in enumerate(c)]
    return [sum(p[j]*Q(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]


def split(b):
    rows=[b]
    while len(rows[-1])>1:
        a=rows[-1]
        rows.append([(x+y)/2 for x,y in zip(a,a[1:])])
    return [s[0] for s in rows],[s[-1] for s in rows[::-1]]


def bound(c,low,high):
    """Certify every attenuation by de Casteljau subdivision."""
    stack=[(0,bernstein(c))]
    panels=0
    while stack:
        k,b=stack.pop()
        if min(b)>=low and max(b)<=high:
            panels+=1
        else:
            need(k<64 and low<=b[0]<=high and low<=b[-1]<=high,"upper certificate rejected")
            stack.extend((k+1,v) for v in split(b))
    return panels


def verify(proposal):
    n=proposal["n"]
    d,L=map(Q,(proposal["delta"],proposal["minimum"]))
    c=list(map(Q,proposal["coeff"]))
    u=list(map(Q,proposal["sites"]))
    U=Q(proposal["upper"])
    need(n>=3 and n%2==1 and len(c)==n and len(u)==n-1 and d>=0 and L>0,"parameters")
    need(min(c)>0 and sum(x*(-1)**i for i,x in enumerate(c))==0,"linear drift")
    count=bound(c,1-U,1+U-4*d*sum(c)/L)
    low=pair(u,d,L)
    need(0<=U-low<Q(3,PREC),"upper/lower gap")
    return dict(n=n,d=d,L=L,c=c,lo=low,hi=U,panels=count)


@lru_cache(maxsize=160)
def design(n,d,L):
    if not 2<=n<=16 or d<0 or L<=0:
        raise ValueError("Certified implementation supports 2 to 16 half-cycles with positive design scale")
    if n%2:
        return verify(propose(n,d,L))
    r,s,_=intensity(n,d,L)
    return dict(n=n,d=d,L=L,c=[s*k for k in coefficients(n)[1:]],lo=r,hi=r,panels=0)


def evaluate(values,delta=0,minimum=0):
    t=list(map(number,values))
    n=len(t)-1
    d,L=number(delta),number(minimum)
    if min(d,L)<0:raise ValueError("Negative tolerance or lower bound")
    if not 2<=n<=16:raise ValueError("Supply baseline plus 2 to 16 switching temperatures")
    r=design(n,d,L) if L else design(n,Q(0),Q(1))
    c=r["c"]
    D=[(-1)**k*(b-a) for k,(a,b) in enumerate(zip(t,t[1:]))]
    raw=sum(x*y for x,y in zip(c,D))
    g=2*d*sum(c)
    U=r["hi"]
    if not L:
        # No informative uniform relative bound for d > 0. Retain the
        # guaranteed interval using the best ideal filter for this parity.
        q=raw
        lo=max(Q(0),(raw-g)/(1+U))
        hi=(raw+g)/(1-U)
        rel=(Q(1),Q(1)) if d else (r["lo"],r["hi"])
    else:
        q=raw+g
        lo=max(L,(q-2*g)/(1+U-2*g/L))
        hi=q/(1-U)
        rel=(r["lo"],r["hi"])
    flags=[]
    if n >= 4:
        failure = screen4(D[:4], d)
        if failure and failure != "increment order":
            flags.append(failure)
    if hi<lo or hi<=0:flags.append("empty positive interval")
    for j in range(2,n):
        for i in range(j%2,j,2):
            if (-1)**j*(D[j]-D[i])>=4*d:flags.append("increment order")
    return dict(n=n,q=q,interval=[lo,hi],risk=rel,c=c,offset=g if L else Q(0),flags=sorted(set(flags)))


def make():
    witnesses=[]
    rows=[]
    for d in (Q(0),Q("0.1"),Q("0.5")):
        for n in range(2,11):
            L=Q(20)
            if n%2:
                w=propose(n,d,L)
                witnesses.append(w)
                g=verify(w)
            else:
                g=design(n,d,L)
            constant=intensity(n,d,L)[0]
            need(constant<=g["lo"] if n%2 else constant==g["lo"],"drift penalty")
            rows.append(dict(n=n,L_K=20,delta_K=decimal(d,1),constant=decimal(constant,14,1),
                affine_lower=decimal(g["lo"],14,-1),affine_upper=decimal(g["hi"],14,1),
                panels=g["panels"],offset_exact_K=str(2*d*sum(g["c"])),
                signed_increment_coefficients_exact=" ".join(map(str,g["c"])),
                offset_preview_K=decimal(2*d*sum(g["c"]),14),
                coefficients_preview_only=" ".join(decimal(x,24) for x in g["c"])))
    out=io.StringIO(newline="")
    tab=csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator="\n")
    tab.writeheader()
    tab.writerows(rows)
    return {"drift.csv":out.getvalue(),"odd_certificates.json":json.dumps(witnesses,indent=2)+"\n"}


def check(emit=False):
    docs=make()
    for file,body in docs.items():
        f=HOME/"results"/file
        if emit:f.write_text(body,encoding="utf-8",newline="\n")
        need(f.read_text(encoding="utf-8")==body,"Drift in "+file)
    rows=list(csv.DictReader(io.StringIO(docs["drift.csv"])))
    need(len(rows)==27,"exact drift table")
    for row in rows:
        c=list(map(Q,row["signed_increment_coefficients_exact"].split()))
        n=int(row["n"])
        d,L=Q(row["delta_K"]),Q(row["L_K"])
        need(len(c)==n and sum((-1)**k*x for k,x in enumerate(c))==0,
             "exact cancellation in exported coefficients")
        need(Q(row["offset_exact_K"])==2*d*sum(c),"exact exported offset")
        if n%2==0:
            _,s,_=intensity(n,d,L)
            need(c==[s*v for v in coefficients(n)[1:]],"even rule changed on export")
    items=json.loads(docs["odd_certificates.json"])
    print("27 drift designs and",len(items),"odd-record lower/upper certificates verified,",
          sum(verify(x)["panels"] for x in items),"exact Bernstein panels.")


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--emit",action="store_true")
    p.add_argument("--delta",default="0")
    p.add_argument("--minimum",default="0")
    p.add_argument("--temperatures",nargs="+",help="baseline followed by switching readings")
    a=p.parse_args()
    if not a.temperatures:
        check(a.emit)
        return
    try:
        ans=evaluate(a.temperatures,a.delta,a.minimum)
    except (ValueError,ArithmeticError) as e:
        p.error(str(e))
    if ans["flags"]:
        p.error("Necessary test failed: "+", ".join(ans["flags"]))
    fmt=lambda z:[decimal(z[0],12,-1),decimal(z[1],12,1)]
    print(json.dumps(dict(half_cycles=ans["n"],estimate_K=decimal(ans["q"]),
        guaranteed_K=fmt(ans["interval"]),minimax_relative_enclosure=fmt(ans["risk"]),
        exact_coefficients=list(map(str,ans["c"])),exact_intercept=str(ans["offset"]),
        scope="Affine readout drift, equal half-cycles, exact cold start. Necessary tests only. "
              "If risk is one, the point estimate uses the ideal filter and carries only the interval guarantee."),
        indent=2))


if __name__=="__main__":
    main()
