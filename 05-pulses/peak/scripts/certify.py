"""Enclose the tabulated design radii and sample times using integers only.

This independent checker reads rational candidate parameters, never imports the
root solver, and bounds all negative exponentials by repeated directed squaring.
Its comparisons instantiate the hypotheses of the mathematical certificates in
Sampling.enclose, Sampling.five_sites, Timing.three_site_bound and Timing.localize.
The Python execution is outside the Lean kernel.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import csv
import json

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"results"
BITS=870
M=406
DEN=1<<BITS
N=1<<M
EP=F("1e-24")
DP=F("1e-14")
DR=F("1e-28")

def require(ok,msg):
    if not ok:raise ArithmeticError(msg)

@dataclass(frozen=True)
class I:
    lo:F
    hi:F
    def __post_init__(self):
        require(self.lo<=self.hi,"reversed interval")
    def __add__(self,b):
        b=wrap(b)
        return I(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self+(-wrap(b))
    def __rsub__(self,b):return wrap(b)+(-self)
    def __mul__(self,b):
        b=wrap(b)
        z=(self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi)
        return I(min(z),max(z))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=wrap(b)
        require(b.lo>0,"division by a nonpositive interval")
        return self*I(1/b.hi,1/b.lo)

def wrap(x):
    if isinstance(x,I):return x
    if not isinstance(x,(int,F)):raise TypeError(type(x))
    return I(F(x),F(x))

@lru_cache(maxsize=2048)
def exp_minus(q):
    """(1-q/N)^N <= exp(-q) <= (1+q/N)^(-N), N=2^M.
    At each of the M stages round down/up on the mesh 2^(-BITS).
    """
    require(isinstance(q,F) and 0<=q<N,"exp argument out of range")
    a,b=q.numerator,q.denominator*N
    lo=((b-a)*DEN)//b
    hi=(b*DEN+b+a-1)//(b+a)
    for _ in range(M):
        lo=(lo*lo)>>BITS
        hi=(hi*hi+DEN-1)>>BITS
    return I(F(lo,DEN),F(hi,DEN))

def fixed(q,digits,direction):
    m=10**digits
    n=(q.numerator*m)//q.denominator if direction<0 else -((-q.numerator*m)//q.denominator)
    return ("-" if n<0 else "")+str(abs(n)//m)+"."+str(abs(n)%m).zfill(digits)

def curve(d,p,s):
    """s=-d log(x), positive. Returns x, x^p, kernel, chord deficit and basis."""
    x=exp_minus(s/d)
    xp=exp_minus(s*p/d)
    K=(1-exp_minus(s))/(1-x)
    return x,xp,K,1+(d-1)*x-K,xp-x

def test_gap(d,p,t,u):
    a=curve(d,p,t)
    b=curve(d,p,u)
    return a[3]/a[4]*b[4]-b[3]

def check(row):
    d,p,c,E,l,t,r=[F(row[k]) for k in ("d","p","c","E","s_left","s_pivot","s_right")]
    require(0<d<1 and 2*d/3<p-DP<p+DP<d and 1-d<c<1 and E>EP,"parameter domain")
    U,L=E+EP,E-EP
    # At x=0 and x=1 the residual is exactly -E. Both B and c are positive.
    B=d-1+c
    def res(s):
        x,xp,K,_,_=curve(d,p,s)
        return K-1-E-B*x+c*xp
    centers=[l,t,r]
    require(l*(1-DR)>t*(1+DR)>t*(1-DR)>r*(1+DR)>0,"unordered sites")
    for j,s in enumerate(centers):
        a,b=s*(1-DR),s*(1+DR)
        xa,xpa,Ka,_,_=curve(d,p,a)
        xb,xpb,Kb,_,_=curve(d,p,b)
        # All x between xb and xa, K decreasing and x^p increasing.
        low=Ka.lo-1-E-B*xa.hi+c*xpb.lo
        high=Kb.hi-1-E-B*xb.lo+c*xpa.hi
        require(-U<=low<=high<=U,"narrow interval is not enclosed")
        mid=res(s)
        if j==1:require(mid.hi<min(res(a).lo,res(b).lo),"middle is not a trough")
        else:require(max(res(a).hi,res(b).hi)<mid.lo,"outer maximum comparison")
    require(res(t).hi<min(res(l).lo,res(r).lo),"site comparison")
    # Five strictly physical sites, including two very close to the limiting modes.
    sites=[F(180),l,t,r,d*F("1e-35")]
    require(all(a>b for a,b in zip(sites,sites[1:])) and sites[-1]>0,"physical witness order")
    for i,s in enumerate(sites):
        val=res(s)
        require(val.hi<=-L if i%2==0 else L<=val.lo,"lower alternation")
    # An independent three-site lower bound plus exclusion of exponents on either side.
    require(2*L<=min(test_gap(d,p,t,l).lo,test_gap(d,p,t,r).lo),"three-site bound")
    left=test_gap(d,p-DP,t,l).lo-2*U
    right=test_gap(d,p+DP,t,r).lo-2*U
    require(min(left,right)>0,"one-sided exclusion")
    # These decimal endpoints are rounded outward once more for printing.
    return {"d":row["d"],"p_lower":fixed(p-DP,18,-1),"p_upper":fixed(p+DP,18,1),
            "E_lower":fixed(L,27,-1),"E_upper":fixed(U,27,1),
            "left_margin_lower":fixed(left,30,-1),"right_margin_lower":fixed(right,30,-1)}

def main():
    with (OUT/"optimal_designs.csv").open(encoding="utf-8") as f:rows=list(csv.DictReader(f))
    cert=[check(row) for row in rows]
    require(len(cert)==len(set(r["d"] for r in cert))==30,"expected 30 distinct records")
    with (OUT/"timing_intervals.csv").open("w",encoding="utf-8",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(cert[0]))
        w.writeheader()
        w.writerows(cert)
    summary={"verified_rows":len(cert),"bits":BITS,"squarings":M,
        "risk_tolerance":str(EP),"fraction_tolerance":str(DP),"relative_site_window":str(DR),
        "min_left_margin_lower":min(r["left_margin_lower"] for r in cert),
        "min_right_margin_lower":min(r["right_margin_lower"] for r in cert),
        "half":next(r for r in cert if F(r["d"])==F(1,2))}
    print(json.dumps(summary,indent=2))
    (OUT/"timing_check.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")

if __name__=="__main__":main()
