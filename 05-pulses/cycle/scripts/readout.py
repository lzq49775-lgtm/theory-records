"""Exact arithmetic for the two pulse protocols. Run with --help.

Temperature, swing, L and absolute errors use K (temperature endpoints may
also be in degrees Celsius). For a unit-power experiment K/W is equivalent.
All numeric input is read as decimal or rational. JSON strings are exact.
"""
from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction as Q
from screen4 import screen4
from functools import lru_cache
from pathlib import Path
import json

HOME = Path(__file__).resolve().parents[1]
with (HOME/"results"/"rules.csv").open(encoding="utf-8",newline="") as f:
    RULES = {row["level"]:{k:Q(v) for k,v in row.items() if k!="level"} for row in DictReader(f)}


def number(v):
    return Q(str(v))


@lru_cache(maxsize=None)
def coefficients(n):
    """All coefficients (including 1) of T_n(1+2z), as integers."""
    if not 0 <= n <= 64:
        raise ValueError("This implementation supports 0 to 64 half-cycles")
    s,t = (1,),(1,2)
    for _ in range(n):
        s,t = t,tuple(x+4*y-z for x,y,z in
                      zip((*[2*r for r in t],0),(0,*t),(*s,0,0)))
    return s


def optimum(n,e=0,d=0):
    e,d = number(e),number(d)
    if n < 1 or not (0 <= e < 1 and 0 <= d <= 1-e):
        raise ValueError("Require n >= 1, 0 <= e < 1, d >= 0, e+d <= 1")
    C = sum(coefficients(n))
    return (1+e*C+d*(C-1))/(C+e)


def intensity(n,delta=0,minimum=0):
    """Risk, gain on raw sum and intercept in the endpoint-noise problem."""
    delta,L = number(delta),number(minimum)
    if n < 1 or min(delta,L) < 0:
        raise ValueError("Positive segment count and nonnegative bounds required")
    C = sum(coefficients(n))
    g = 2*delta*(C-1)
    r = (L+g)/(C*L+g) if L+g > 0 else Q(1,C)
    return r,(1-r)/(C-1),2*delta*(1-r)


def cycle(samples,delta=0,minimum=0):
    t = list(map(number,samples))
    n = len(t)-1
    delta,L = number(delta),number(minimum)
    r,s,offset = intensity(n,delta,L)
    c = coefficients(n)
    C = sum(c)
    D = [(-1)**k*(t[k+1]-t[k]) for k in range(n)]
    raw = sum(w*v for w,v in zip(c[1:],D))
    z = 2*delta
    g = z*(C-1)
    low = max(L,(raw-g)/(C+1))
    high = (raw+g)/(C-1)
    # Some additional necessary conditions for finite positive modes.
    # Their intersection with the guaranteed interval need not be sharp.
    lower = max([low] + [v-z for v in D[1::2]] + [(v-z)/2 for v in D[::2]])
    upper = min([high] + [v+z for v in D[::2]])
    flags = []
    if n >= 4:
        failure = screen4(D[:4], delta)
        if failure and failure != "increment order":
            flags.append(failure)
    if lower>upper or upper<=0:
        flags.append("empty positive interval")
    if min(D)+z <= 0:
        flags.append("nonpositive signed increment")
    for parity,kind in enumerate(("trough","peak")):
        seq = t[parity::2]
        if any(v+z <= u for j,v in enumerate(seq) for u in seq[:j]):
            flags.append(kind+" order")
    for parity,kind in enumerate(("heating","cooling")):
        seq = D[parity::2]
        if any((v-u)*((-1)**parity) >= 2*z for j,v in enumerate(seq) for u in seq[:j]):
            flags.append(kind+" increment order")
    if max([L]+[v-z for v in D[1::2]]+[(v-z)/2 for v in D[::2]]) >= min(v+z for v in D[::2]):
        flags.append("strict swing comparison")
    return dict(segments=n,C=C,weights=list(c[1:]),Q=raw/C,interval=[low,high],
                necessary_range=[lower,upper],relative_minimax=r,
                relative_estimate=s*raw+offset,flags=flags,
                note="Conditional on the model. Discard estimates if any flag is raised. Passing is not a consistency proof.")


def step(level,x,y,f1=0,f2=0,eta=None,jitter=0):
    """Step readings are temperature rises at the same input power as the pulses."""
    r = RULES[level]
    x,y,f1,f2,jitter = map(number,(x,y,f1,f2,jitter))
    if min(f1,f2,jitter)<0 or jitter>=1:
        raise ValueError("Invalid floors or timing bound")
    e = r["e"]
    eta = e if eta is None else number(eta)
    if eta < 0 or eta+jitter+eta*jitter > e:
        raise ValueError("Combined relative error exceeds selected design")
    a,b,U = r["A"],r["B"],r["U"]
    q,G = a*x-b*y,a*f1+b*f2
    ix = [max(Q(0),(x-f1)/(1+e)), (x+f1)/(1-e)]
    iy = [max(Q(0),(y-f2)/(1+e)), (y+f2)/(1-e)]
    flags = []
    if ix[1] <= iy[0]*r["i"]/r["j"] or iy[1] <= ix[0]:
        flags.append("monotone concave step incompatible")
    lo,hi = max(Q(0),(q-G)/(1+U)),(q+G)/(1-U)
    if lo>hi or hi<=0:
        flags.append("empty positive interval")
    return dict(level=level,p=r["p"],q=r["q"],budget=e,relative_bound=U,
                extra_absolute=G,estimate=q,interval=[lo,hi],flags=flags,
                note="Use only at the displayed times in a separate uninterrupted step. Discard estimates if flagged.")


def main():
    p = ArgumentParser(description=__doc__)
    sub = p.add_subparsers(required=True,dest="protocol")
    c = sub.add_parser("cycle",help="switching temperatures including cold baseline")
    c.add_argument("samples",nargs="+")
    c.add_argument("--delta",default="0",help="absolute uncertainty per temperature")
    c.add_argument("--minimum",default="0",help="independently known lower bound on the true swing")
    s = sub.add_parser("step",help="temperature rises in one uninterrupted step")
    s.add_argument("level",choices=tuple(RULES))
    s.add_argument("x")
    s.add_argument("y")
    s.add_argument("--f1",default="0")
    s.add_argument("--f2",default="0")
    s.add_argument("--eta",default=None,help="relative readout error as a fraction, defaults to full budget")
    s.add_argument("--jitter",default="0",help="relative time error as a fraction")
    args = vars(p.parse_args())
    mode = args.pop("protocol")
    try:
        ans = (cycle if mode=="cycle" else step)(**args)
    except (ValueError,ZeroDivisionError) as exc:
        p.error(str(exc))
    print(json.dumps(ans,default=str,ensure_ascii=False,indent=2))
    if ans["flags"]:
        raise SystemExit(2)


if __name__=="__main__":
    main()
