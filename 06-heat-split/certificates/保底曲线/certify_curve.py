"""A rational polygonal enclosure of both *whole* curves, Python 3.10+.

Usage: python -B certify_curve.py [--build]
--build writes curves.json. Normal mode recalculates all bounds and verifies the
saved data against the newly certified values. No external library is required.
Assumptions: the two concavity results and the endpoint reduction in README.md.
"""
import argparse,csv,json
from contextlib import redirect_stdout
from decimal import localcontext
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from pathlib import Path
from hashlib import sha256
HERE=Path(__file__).resolve().parent
def module(key,name):
    p=spec_from_file_location(key,HERE.parent/name/"certify.py")
    z=module_from_spec(p)
    p.loader.exec_module(z)
    return z
free=module("floor","保底极值")
band=module("limits","双约束")
v=band.v
Q, I, iv, check, d = band.Q,band.I,band.iv,band.check,band.d
S=10**24
START=S//10**12
check(Q==free.Q and Q%S==0,"incompatible scale")
def down(z):
    return z.lo*S//Q
def up(z):
    return -((-z.hi*S)//Q)

def plateaus():
    # Recheck the two transitions and the relevant global curvature constants.
    with redirect_stdout(StringIO()):
        ac=free.transition()
        band.compare()
        ad,gd=band.onset(band.rows("candidates.csv")[0])
    b=free.iv("1.274510419457473674464444034076008824412211080556350281368748")+free.I(0,Q//10**60)
    x=free.exp(b)-1
    t=b+b/x
    g=(1-t/free.exp(t-1))/x
    check(up(1-ac)==255216432493596239353309,"free onset")
    check(up(1-ad)==34386563547827616837563,"band onset")
    return {"F":(1-ac,g), "B":(1-ad,gd)}

def certify_free(n,b):
    # Interval bisection endpoints are supplied by a completely untrusted file.
    delta=free.iv(F(n,S))
    T=free.iv(b)+free.I(-Q//10**51,Q//10**51)
    check(free.iv(1).hi<T.lo<T.hi<free.iv(24).lo,"free search interval")
    def score(t):
        x=free.exp(t)-1
        h=free.log(1+delta*x)
        return delta*t*(1+h)-h*(h+(1+delta*x)/(1+x))
    free.sign_change(T,score)
    x=free.exp(T)-1
    h=free.log(1+delta*x)
    k=T/x
    check(min(h.lo,k.lo,(1-k-h).lo)>0,"active free root")
    g=(h-delta*T)/(T+x*h)
    m=k*(1-k-h)/((k+h)*(k+h))
    a=g-m*delta
    check(g.lo>0 and a.lo>0 and m.lo>0,"free tangent")
    return [n,down(g),up(a),up(m)]

def certify_joint(n,s,t,u,mu):
    delta=iv(F(n,S))
    l,x,y,k=map(iv,(s,t,u,mu))
    y=y*(1-iv("1e-47"))
    check(min(l.lo,x.lo,y.lo)>Q//10**14 and max(l.hi,x.hi,y.hi)<Q,"joint radius")
    check(min((2*d-v.L(d)*x).lo,(2*d-v.L(-d)*y).lo)>0,"finite, band")
    g,grad=v.model(l,x,y)
    t=v.L(-d)*y
    A=(v.L(d)-v.L(d-t))/t
    b=v.Lp(d-t)
    h=1-A
    theta=l/(1+l)
    E=1-theta*y*A
    C=theta*y*(l+h)/E
    nu=k*E
    check(min(g.lo-Q//10**14,C.lo,(delta-C).lo,nu.lo,Q-nu.hi)>0,"strict joint point")
    # Derivative of the true relative temperature drop, independent of alpha.
    cgrad=(1/(1+l)+l/(l+h)+theta*(1-theta)*y*A/E,
           iv(0),1+(A-b)/(l+h)+theta*y*b/E)
    err=35*I(0,sum((z-nu*w).mag() for z,w in zip(grad,cgrad,strict=True)))
    check(err.hi < Q//10**34,"support residual")
    upper=g*v.exp(err)
    a=upper*(1-nu)
    m=upper*nu/C
    check(a.lo>0 and m.lo>0,"joint support")
    return [n,down(g),up(a),up(m)]

def cap(rows,d):
    # Each ordinate is in multiples of 1/S. Evaluate at d/S.
    return min(a*S+b*d for _,_,a,b in rows)

def relative(rows):
    # Ratio of the minimum of adjacent upper tangents to the lower chord.
    largest=F(1)
    for left,right in zip(rows,rows[1:]):
        x,y,a,b=left
        u,v,p,q=right
        check(0<x<u and 0<y<=v and min(a,b,p,q)>=0,"ordered, nonnegative")
        points=[x,u]
        if b!=q:
            c=F((p-a)*S,b-q)
            if x<c<u:points.append(c)
        for t in points:
            r=F(cap([left,right],t)*(u-x),S*((u-t)*y+(t-x)*v))
            check(r>=1,("inverted bounds",x,u,t))
            if r>largest:
                largest=r
                worst=(x,u)
    # The intersection of ALL upper lines is still no lower than the curve.
    # Also check both ends of each linear lower piece against every upper line.
    for x,y,_,_ in rows:
        check(cap(rows,x)>=y*S,("global compatibility",x))
    print("Worst interval in delta times 1e24",worst,"ratio",float(largest),flush=True)
    check(largest < F(10001,10000),("width",float(largest)))
    return largest

def verify():
    onsets=plateaus()
    tables={"F":[],"B":[]}
    e=v.exp(iv(1))
    e2=e*e
    e7=e2*e2*e2*e
    check(e7.lo>1000*Q,"exp(35)>1e15")
    with (HERE/"trial.csv").open(encoding="utf8",newline="") as stream:
        data=csv.reader(stream)
        check(next(data)==["kind","delta_e24","b_or_lambda","x","y","mu"],"headings")
        for kind,t,b,x,y,mu in data:
            n=int(t)
            check(START<=n<up(onsets[kind][0]) and n*Q < S*onsets[kind][0].lo,"active")
            row=certify_joint(n,b,x,y,mu) if kind=="B" else certify_free(n,b)
            tables[kind].append(row)
    for kind,rows in tables.items():
        h,g=onsets[kind]
        rows.sort()
        check(rows[0][0]==START and rows[0][1]>S//10**14,"lower anchor at smallest drop")
        # Monotonicity hence supplies the same lower bound for every larger drop.
        for n in [up(h),S]:
            rows.append([n,down(g),up(g),0])
        r=relative(rows)
        ppm=-((-10**6*(r-1))//1)
        print(kind,len(rows),"nodes. Continuous relative gap <=",ppm,"parts per million.")
    benchmarks=[("F","6",89741367),("F","5",94104084),("F","4",96649555),("F","3",98254542),
                ("F","2",99252936),("F","1",99808831),("F",".5",99948672),("F",".1",99997454),
                ("B",".11",97202267),("B",".10",98137983),("B",".08",98913620),("B",".05",99517371),
                ("B",".01",99940850),("B",".001",99995403)]
    for key,goal,u in benchmarks:
        n=S-u*(S//10**8)
        v0=next(y for x,y,a,b in tables[key] if x==n+S//10**8)
        check(100*cap(tables[key],n)<F(goal)*S*S and 100*v0>F(goal)*S,
              ("inverse threshold",key,goal,u))
    print("PASS. All 14 sufficiency benchmarks, including the next lower grid setting.")
    return {"scale":str(S),"minDrop":str(START),**{k:[[str(i) for i in r] for r in v] for k,v in tables.items()}}

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--build",action="store_true")
    args=parser.parse_args()
    with localcontext() as ctx:
        ctx.prec=116
        out=(json.dumps(verify(),separators=(",",":"))+"\n").encode("ascii")
    path=HERE/"curves.json"
    if args.build:path.write_bytes(out)
    check(out==path.read_bytes(),"archive")
    print("PASS",path.name,len(out),"bytes",sha256(out).hexdigest())

