"""PFCT-S portfolio with a checkable floor bound and optional accuracy target.

python -B certified.py example.json --epsilon 1/100
The full tiered algorithm is used only if the verified bound needs it.
"""
from fractions import Fraction as Q
from math import gcd, lcm
from functools import reduce
import argparse, json
from pathlib import Path
from plan import solve_instance
from check_plan import check, read


def ordered(data):
    a, b, f = [tuple(map(Q, data[k])) for k in ("supply", "demand", "fee")]
    order = sorted(range(len(a)), key=lambda i: (-f[i],i))
    return tuple(a[i] for i in order), b, tuple(f[i] for i in order)+(Q(0),)


def loss_scale(a, b, f):
    """One row-degree lower bound per prefix, using a finite set of scales."""
    # g is the common rational unit. It only suggests useful multipliers.
    den = lcm(*(x.denominator for x in a+b))
    unit = Q(reduce(gcd, (int(den*x) for x in a+b)), den)
    mus = sorted({z for v in set(a+b) for k in (1,2)
                  for z in (k/v,1/unit-k/v) if z>0})
    lower = list(range(1,len(a)+1))
    witness = [None]*len(a)
    for mu in mus:
        for strict in (False, True):
            def phi(x):
                v = mu*x
                return (v.numerator-int(strict))//v.denominator
            d = -sum(map(phi,b))
            for i, amount in enumerate(a):
                d += phi(amount)
                if i+1+d > lower[i]:
                    lower[i] = i+1+d
                    witness[i] = [str(mu),strict]
    total = sum(v*(f[i]-f[i+1]) for i,v in enumerate(lower))
    return total,witness


def solve(data, epsilon=None):
    out = solve_instance(**data)
    prior, value = check(data,out)
    a, b, f = ordered(data)
    extra, witness = loss_scale(a,b,f)
    lower = max(extra,prior)
    assert lower <= value
    out["base_lower_bound"] = str(prior)
    out["floor_lower_bound"] = str(extra)
    out["multipliers"] = witness
    out["route"] = "portfolio"
    if epsilon is not None:
        eps = Q(epsilon)
        if eps <= 0:
            raise ValueError("epsilon must be positive")
        out["epsilon"] = str(eps)
        if value == 0 or value < (Q(3,2)+eps)*lower:
            out["route"] = "certificate"
        else:
            from tiered import solve as tiered, parameters
            test, flow = tiered(data["supply"],data["demand"],data["fee"],*parameters(eps))
            out["candidate_costs"]["tiered"] = str(test)
            out["route"] = "tiered"
            if test < value:
                value = test
                out["selected"] = "tiered"
                out["flow"] = [list(map(str,row)) for row in flow]
    out["cost"] = str(value)
    out["lower_bound"] = str(lower)
    out["optimal"] = (value == lower)
    out["cost_over_lower_bound"] = str(value/lower) if lower else None
    assert 0 <= lower <= value
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("instance",type=Path)
    ap.add_argument("--epsilon", help="positive rational. Can be very expensive for large instances")
    args = ap.parse_args()
    print(json.dumps(solve(read(args.instance),args.epsilon),indent=2))
