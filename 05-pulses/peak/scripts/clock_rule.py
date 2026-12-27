"""Two freely chosen step readings at half duty with a common readout budget.

Default: pick the least of four certified upper lines over the 20-tick clock.
--spacing w: use the symmetric continuous-time construction with gap w*T.
Use exact R, period, duty and on-power. Enter e as a fraction of R.
All calculation and output rounding are independent of floating point.
"""
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import argparse
import csv
import json

from certify import fixed
from readout import ELOW,screen
from sampling import decimal

ROOT=Path(__file__).resolve().parents[1]
GAP=F("3e-14")


@lru_cache(None)
def read(name):
    with (ROOT/"results"/name).open(encoding="utf-8") as f:
        return tuple(csv.DictReader(f))


def q(x):
    return F(str(x))


def grid_plan(e):
    e=q(e)
    if not 0<=e<=F(".01"):
        raise ValueError("Grid design requires 0 <= e <= 0.01.")
    rows=read("clock_rules.csv")
    switches=read("clock_switches.csv")
    if len(rows)!=4 or len(switches)!=3:raise ValueError("Incomplete clock data")
    lines=[F(r["U"])+F(r["gain"])*e for r in rows]
    k=lines.index(min(lines))
    current=0
    unresolved=None
    for i,x in enumerate(switches):
        if e<=F(x["e_lower"]):break
        if e<F(x["e_upper"]):
            unresolved=i
            break
        current+=1
    possible=[current] if unresolved is None else [current,current+1]
    if k not in possible:
        raise ArithmeticError("Inconsistent switch data")
    r=rows[k]
    if F(r["B"])+F(r["C"])!=F(r["gain"]) or F(r["gap"])!=GAP:
        raise ArithmeticError("Inconsistent clock coefficients")
    return dict(i=int(r["i"]),j=int(r["j"]),p=F(r["first_T"]),v=F(r["second_T"]),
        A=F(r["A"]),B=F(r["B"]),C=F(r["C"]),U=F(r["U"]),
        allowance=e,bound=lines[k],lower=lines[k]-GAP,
        status="unique optimal tick pair" if unresolved is None else "inside a switch bracket",
        candidates=[[int(rows[i]["i"]),int(rows[i]["j"])] for i in possible],
        all_upper=lines)


def symmetric(e,spacing):
    """Propagate each 26-place root interval to a rational implementable rule.

    The ideal central-difference radius is E + 0.9*(w/2)^2 before readout
    noise. Replacing A, B, C, p by interval midpoints changes the kernel
    by at most dA+dB+2*dC/w + (beta+chi)*dp/(2.71828*(p_low-w/2)).
    The last term uses ClockError.step_diff. All coefficients are exact
    rationals, so additional rounding by an instrument must be allowed for.
    """
    e,w=q(e),q(spacing)
    if not 0<w<=F(".1") or e<0:
        raise ValueError("Symmetric design requires 0 < w <= 0.1 and e >= 0.")
    lower,upper={},{}
    for r in read("free_limit.csv"):
        lower[r["parameter"]]=F(r["lower"])
        upper[r["parameter"]]=F(r["upper"])
    if set(lower)!=set(("A","B","C","p","E","z1","z2","z3","z4")) or any(
            upper[k]-lower[k]!=F("1e-26") for k in lower):
        raise ValueError("Invalid free design intervals")
    mid={k:(lower[k]+upper[k])/2 for k in lower}
    rad={k:upper[k]-mid[k] for k in lower}
    A,B,C,p=(mid[k] for k in ("A","B","C","p"))
    alpha=A-B
    beta=B/2+C/w
    chi=C/w-B/2
    if min(alpha,beta,chi)<=0 or lower["p"]<=w/2:
        raise ArithmeticError("Unexpected sign or time interval")
    change=rad["A"]+rad["B"]+2*rad["C"]/w+(beta+chi)*rad["p"]/(ELOW*(lower["p"]-w/2))
    U=upper["E"]+F(".9")*(w/2)**2+change
    return dict(p=p-w/2,v=p+w/2,A=alpha,B=beta,C=chi,U=U,
        allowance=e,bound=U+(beta+chi)*e,lower=lower["E"],rounding=change,
        status="symmetric finite difference, no exact optimality claim for these times")


def evaluate(T,R,P,e,X=None,Y=None,spacing=None,dtX=0,dtY=0):
    T,R,P,e,dtX,dtY=map(q,(T,R,P,e,dtX,dtY))
    if min(T,R,P)<=0 or min(dtX,dtY)<0:
        raise ValueError("Positive T, R and P and nonnegative time tolerances are required.")
    plan=grid_plan(e) if spacing is None else symmetric(e,spacing)
    p,v,A,B,C=(plan[k] for k in ("p","v","A","B","C"))
    dx,dy=dtX/T,dtY/T
    if dx>=p or dy>=v:
        raise ValueError("Time boxes must stay strictly positive.")
    timing=B*dx/(ELOW*(p-dx))+C*dy/(ELOW*(v-dy))
    total=P*R*(plan["bound"]+timing)
    out=dict(model="Positive collocated relaxation modes, fixed reference, d=1/2, exact R,T,P.",
        design_comparison="For nominal times without offsets. Readout errors independently bounded by e*R.",
        readout_limit_K_W=decimal(e*R),timing_status=plan["status"],
        fractions_T=[decimal(p),decimal(v)],times_s=[decimal(p*T),decimal(v*T)],
        formula="peak rise = P*(A*R+B*X-C*Y) plus or minus bound_K",
        coefficients={k:decimal(plan[k]) for k in ("A","B","C")},
        U_ideal_readout=fixed(plan["U"],18,1),
        nominal_readout_component_K=fixed((B+C)*e*P*R,15,1),
        timing_component_K=fixed(timing*P*R,15,1),bound_K=fixed(total,15,1))
    if spacing is None:
        out.update(ticks=[plan["i"],plan["j"]],possible_optimal_ticks=plan["candidates"],
            grid_minimax_fraction_at_nominal_times=[fixed(plan["lower"],18,-1),
                                                     fixed(plan["bound"],18,1)])
    else:
        out["coefficient_and_time_rounding_in_U"]=fixed(plan["rounding"],32,1)
    if (X is None)!=(Y is None):raise ValueError("Provide both X and Y or neither.")
    if X is not None:
        X,Y=q(X),q(Y)
        status=screen(R,X,Y,F(0),e*R,e*R,p/v,dx/v,dy/v)
        estimate=P*(A*R+B*X-C*Y)
        out.update(screen=status,peak_rise_K=decimal(estimate),
            peak_rise_interval_K=[fixed(estimate-total,15,-1),fixed(estimate+total,15,1)])
    return out


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for key,unit in [("T","period in seconds"),("R","DC thermal resistance in K/W"),
                     ("P","on-power in W"),("e","fractional step tolerance, e.g. 0.0001")]:
        ap.add_argument("--"+key,required=True,help=unit)
    for key,unit in [("X","first ordinate in K/W"),("Y","second ordinate in K/W"),
                     ("spacing","positive normalized separation for a symmetric design")]:
        ap.add_argument("--"+key,help=unit)
    for key in ("dtX","dtY"):
        ap.add_argument("--"+key,default="0",help="absolute time uncertainty in seconds")
    try:
        print(json.dumps(evaluate(**vars(ap.parse_args())),indent=2))
    except (ValueError,ZeroDivisionError) as err:
        ap.error(str(err))
