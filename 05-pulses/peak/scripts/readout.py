"""Apply a verified timing row with independent deterministic tolerances.

All arithmetic for the estimate and error bounds is rational. Numerical output
for bounds is rounded outwards. The program is separate from the Lean proof.
"""
from __future__ import annotations
from fractions import Fraction as F
from functools import lru_cache
import argparse
import csv
import json
import math
from pathlib import Path
from certify import fixed
from sampling import decimal

ROOT = Path(__file__).resolve().parents[1]
SIMPLE = dict(id="3/7",d="1/2",p="3/7",A="0.502710344",B="0.697587551",
              C="0.197583837",U="0.002714060")
ELOW = F("2.71828")
if not ELOW < sum((F(1,math.factorial(j)) for j in range(10)),F()):
    raise ArithmeticError("Bad lower enclosure of e")

@lru_cache(None)
def rules():
    with (ROOT/"results/engineering_rules.csv").open(encoding="utf-8") as f:
        raw=list(csv.DictReader(f))
    with (ROOT/"results/readout_guarantees.csv").open(encoding="utf-8") as f:
        noise=list(csv.DictReader(f))
    for a,b in zip(raw,noise,strict=True):
        if any(a[k]!=b[k] for k in ("id","d","B","C","U")):
            raise ValueError("Readout and timing tables disagree")
        a.update(max_each=b["max_each"],excess=b["excess"])
    lookup={F(r["d"]):r for r in raw}
    if len(lookup)!=30:
        raise ValueError("Incomplete table of verified designs")
    return lookup

def rule(d,simple=False):
    if simple and d!=F(1,2):
        raise ValueError("3/7 timing is restricted to d=1/2")
    if d not in rules():
        raise ValueError("Choose an exact listed duty. Use fractions for 1/3 and 2/3.")
    return SIMPLE if simple else rules()[d]

def positive_log(z,steps=40):
    """Enclose log z for 1<=z<=2 by the atanh series and a geometric tail."""
    if not 1<=z<=2:
        raise ValueError("log reduction failed")
    v=(z-1)/(z+1)
    s=sum((2*v**i/i for i in range(1,2*steps,2)),F())
    tail=2*v**(2*steps+1)/((2*steps+1)*(1-v*v))
    return s,s+tail

@lru_cache(None)
def log2_pair():
    return positive_log(F(2))

def log_unit(z):
    if not 0<z<=1:
        raise ValueError("fraction outside (0, 1]")
    k=max(0,z.denominator.bit_length()-z.numerator.bit_length())
    z*=1<<k
    if z<1:
        z*=2
        k+=1
    lo,hi=positive_log(z)
    a,b=log2_pair()
    return lo-k*b,hi-k*a

def feasible_power(n,m,p):
    """Determine n<=m^p. None means too close to resolve by this screen."""
    if p.denominator<=256:
        return n**p.denominator<=m**p.numerator
    lo,hi=log_unit(n)
    a,b=log_unit(m)
    if hi<=p*a:return True
    if lo>p*b:return False
    return None

def screen(R,X,Y,eR,eX,eY,p,dx,dy):
    """Necessary checks, not a test of specimen physics or common-mode errors."""
    if X+eX<=0 or Y+eY<=0 or max(X-eX,Y-eY)>=R+eR:
        raise ValueError("The input box is inconsistent with positive sub-DC steps.")
    if p+dx>=1-dy:
        return "timing ranges overlap, moment screen omitted"
    if X-eX>=Y+eY:
        raise ValueError("The step readings cannot be strictly increasing.")
    if X+eX<Y-eY:
        # At fixed k<1, the least X for Y is R*(1-(1-Y/R)^k).
        # This increases with Y,k and decreases with R by convexity.
        a=feasible_power(1-(X+eX)/(R+eR),1-(Y-eY)/(R+eR),(p-dx)/(1+dy))
        if a is False:
            raise ValueError("Even the most favorable readings violate the moment inequality.")
        if a is None:
            return "near the moment boundary, screen inconclusive"
    return "nominal moments feasible" if eR+eX+eY+dx+dy==0 else "necessary interval checks passed"

@lru_cache(None)
def clock_rows():
    with (ROOT/"results/clock_rules.csv").open(encoding="utf-8") as f:
        raw=list(csv.DictReader(f))
    out={}
    for x in raw:
        k="tick"+x["i"]+"_"+x["j"]
        if not (F(x["first_T"])==F(x["i"])/20<F(x["j"])/20==F(x["second_T"]) and
                F(x["gain"])==F(x["B"])+F(x["C"])):
            raise ValueError("Inconsistent clock entry")
        out[k]=dict(x,id=k,d="1/2",p=x["first_T"])
    if set(out)!={"tick11_12","tick10_14","tick9_17","tick8_20"}:
        raise ValueError("Incomplete clock table")
    return out


def calculate(d,T,R,X,Y,P,eR=0,eX=0,eY=0,eP=0,dtX=0,dtY=0,dd=0,simple=False,ticks=None):
    d,T,R,X,Y,P,eR,eX,eY,eP,dtX,dtY,dd=map(lambda a:F(str(a)),
        (d,T,R,X,Y,P,eR,eX,eY,eP,dtX,dtY,dd))
    if ticks is None:
        r=rule(d,simple)
        q=F(1)
    else:
        if simple or d!=F(1,2) or ticks not in clock_rows():
            raise ValueError("Use a tabulated clock pair at half duty.")
        r=clock_rows()[ticks]
        q=F(r["second_T"])
    p,A,B,C,U=(F(r[x]) for x in ("p","A","B","C","U"))
    if min(T,R,P)<=0 or min(eR,eX,eY,eP,dtX,dtY,dd)<0:
        raise ValueError("Require positive T, R and on-power and nonnegative absolute tolerances.")
    dx,dy=dtX/T,dtY/T
    if dx>=p or dy>=q or dd>=min(d,1-d):
        raise ValueError("Time and duty boxes must stay inside the physical domain.")
    status=screen(R,X,Y,eR,eX,eY,p/q,dx/q,dy/q)
    H=A*R+B*X-C*Y
    V=dd/min(1,2*(d-dd))
    Jx=dx/(ELOW*(p-dx))
    Jy=dy/(ELOW*(q-dy))
    rmax,pmax=R+eR,P+eP
    pieces={"model":U*rmax,"duty":V*rmax,"clock":(B*Jx+C*Jy)*rmax,
            "readout":A*eR+B*eX+C*eY}
    budget=sum(pieces.values())
    terms={k:v*pmax for k,v in pieces.items()}
    terms["power"]=eP*abs(H)
    err=sum(terms.values())
    if err!=pmax*budget+eP*abs(H):
        raise ArithmeticError("budget mismatch")
    gap=None
    if ticks is None and not simple and eR+eP+dx+dy+dd==0 and max(eX,eY)<=R*F(r["max_each"]):
        gap=P*R*F(r["excess"])
    return dict(row=r,screen=status,time_X=p*T,time_Y=q*T,estimate=H,err=budget,
                peak=P*H,bound=err,parts=terms,excess=gap)

def report(data,digits=12):
    def up(v):return fixed(v,digits,1)
    def interval(v,e):return [fixed(v-e,digits,-1),up(v+e)]
    h=data["estimate"]
    v=data["peak"]
    return dict(rule=data["row"],screen=data["screen"],times_s=[decimal(data["time_X"]),
        decimal(data["time_Y"])],estimate_K_W=decimal(h),bound_K_W=up(data["err"]),
        interval_K_W=interval(h,data["err"]),peak_rise_K=decimal(v),
        bound_K=up(data["bound"]),peak_rise_interval_K=interval(v,data["bound"]),
        contributions_K={k:up(x) for k,x in data["parts"].items()},
        worst_case_excess_over_optimal_K=None if data["excess"] is None else up(data["excess"]),
        conditions="Positive linear self response, fixed reference and period, bounded fixed offsets. No model-discrepancy allowance.")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for key,doc in [("d","listed duty, e.g. 1/2"),("T","actual period in s"),
                    ("R","steady resistance in K/W"),("P","on-power in W"),
                    ("X","first step ordinate in K/W"),("Y","second step ordinate in K/W")]:
        ap.add_argument("--"+key,required=True,help=doc)
    for key,unit in [("eR","K/W"),("eX","K/W"),("eY","K/W"),("eP","W"),
                     ("dtX","s"),("dtY","s"),("dd","duty fraction")]:
        ap.add_argument("--"+key,default="0",help=f"absolute error limit in {unit}")
    ap.add_argument("--simple",action="store_true",help="3T/7 instead of printed half-duty timing")
    ap.add_argument("--ticks",help="frozen half-duty pair, e.g. tick10_14. No optimality claim with offsets")
    opts=ap.parse_args()
    try:
        print(json.dumps(report(calculate(**vars(opts))),indent=2))
    except (ValueError,ZeroDivisionError) as e:
        ap.error(str(e))

if __name__=="__main__":
    main()
