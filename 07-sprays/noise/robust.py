"""Rigorous residual-liquid interval without requiring exact low moments.

Readings are the Chebyshev averages at degrees 1..32 on measured diameters
z in [1/2,3/2]. The reference diameter is fixed. All arithmetic is rational.
"""
import argparse
from functools import lru_cache
import json
from verify import ROOT, Q, C, M, upper, lower, require, out, readings

V = [M*x for x in (Q(11,8), Q(51,32), Q(3,8), Q(1,32))]


@lru_cache(None)
def dual(digits):
    """Reuse a pointwise certificate, discarding the special prior."""
    rows = json.loads((ROOT/"candidates.json").read_text(encoding="utf8"))
    row, = [r for r in rows if r["kind"]=="cheb" and r["k"]==32 and r["digits"]==digits]
    a = list(map(Q, row["a"]))
    h = list(map(Q, row["h"]))
    value = upper(row, lower(row))[0]
    delta = value - sum(x*y for x,y in zip(C,h)) - sum(map(abs,a[4:]))/10**digits
    require(delta >= 0 and len(a)==33 and len(h)==4,"unexpected certificate")
    h[0] += delta
    return a, h


def bound(observed, low, high, diameter):
    low, high, diameter = map(Q, (low, high, diameter))
    require(len(observed)==32 and min(low, high, diameter)>=0, "check inputs")
    vals = [Q(1)] + list(map(Q, observed))
    eps = [Q(0)] + [low]*3 + [high]*29
    l = [max(-1,v-e) for v,e in zip(vals,eps)]
    r = [min(1,v+e) for v,e in zip(vals,eps)]
    require(all(x<=y for x,y in zip(l,r)), "inadmissible reading")
    def extreme(poly, sign):
        return sum(x*(hi if sign*x>0 else lo) for x,lo,hi in zip(poly,l,r))
    e1 = extreme([Q(1), Q(1,2)], 1)
    e2 = extreme([Q(9,8), Q(1), Q(1,8)], 1)
    require(e1>=Q(1,2) and e2>=Q(1,4), "infeasible low orders")
    change = M*diameter*(3*e2+3*diameter*e1+diameter**2)
    left, right = Q(0), Q(1)
    for digits in (3,4,6):
        a, h = dual(digits)
        for sign in (-1,1):
            tail = sum(x*(hi if sign*x>0 else lo)
                       for x,lo,hi in zip(a[4:],l[4:],r[4:]))
            def valid(t):
                poly = [x+sign*y-t*z for x,y,z in zip(a[:4],h,V)]
                return sign*(extreme(poly,sign)+tail)+change*max(t,1-t)<=0
            # Only accept endpoints that pass a pointwise sufficient test.
            good, other = (Q(0),Q(1)) if sign<0 else (Q(1),Q(0))
            if not valid(good):
                continue
            for _ in range(56):
                t = (good+other)/2
                if valid(t):
                    good = t
                else:
                    other = t
            if sign<0:
                left = max(left,good)
            else:
                right = min(right,good)
    require(left<=right,"incompatible certificates for this input")
    return left,right


def observed_means(atoms):
    require(sum(w for z,w in atoms)==1 and all(
        Q(1,2)<=z<=Q(3,2) and w>=0 for z,w in atoms),"invalid distribution")
    rows = [(readings(z,32,"cheb"),w) for z,w in atoms]
    return [sum(w*v[j] for v,w in rows) for j in range(1,33)]


def demo():
    return observed_means([(Q(j,2),Q(w,29)) for j,w in enumerate((18,9,2),1)])


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--low",default="1e-6",help="bound for averages 1..3")
    parser.add_argument("--high",default="1e-6",help="bound for averages 4..32")
    parser.add_argument("--diameter",default="1e-4",help="per-drop absolute error in z")
    parser.add_argument("--input",type=argparse.FileType("r",encoding="utf8"),
                        help="JSON array of 32 decimal numbers or fraction strings")
    args = parser.parse_args()
    if args.input:
        values = json.load(args.input,parse_float=str)
        require(type(values)==list and all(type(x) in (int,str) for x in values),
                "need a JSON array of decimals or fractions")
    else:
        print("Using the three-diameter example.")
        values = demo()
    a,b = bound(values,args.low,args.high,args.diameter)
    print("Conditional on support, front, common counting weights and error assumptions.")
    print("Record feasibility has not been certified.")
    print(f"F in [{out(a,False,12)}, {out(b,True,12)}]")
    print("Half-width at most",out((b-a)*500000,True,6),"ppm")
