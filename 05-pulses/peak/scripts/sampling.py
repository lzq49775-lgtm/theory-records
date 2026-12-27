"""Half-duty sampling at 3T/7 and T. All input decimals are treated as rationals.

The certificate bounds model ambiguity and bounded readout errors. The ideal
Foster assumption, exact timing and a known on-power are required throughout.
"""
from fractions import Fraction as F
import argparse
import json

A=F("0.502710344")
B=F("0.697587551")
C=F("0.197583837")
E=F("0.00271406")
LIMIT=F("0.002713419")

def decimal(x):
    """Exact output for terminating decimals, otherwise a fraction."""
    x=F(x)
    base=x.denominator
    for k in (2,5):
        while base%k==0:base//=k
    if base!=1:return str(x)
    a=x.numerator
    q=x.denominator
    if q==1:return str(a)
    n=0
    while (10**n)%q:n+=1
    digits=str(abs(a)*((10**n)//q)).zfill(n+1)
    return ("-" if a<0 else "")+digits[:-n]+"."+digits[-n:]

def sample(R,X,Y,P="1",eR="0",eX="0",eY="0"):
    R,X,Y,P,eR,eX,eY=[F(str(v)) for v in (R,X,Y,P,eR,eX,eY)]
    if R<=0 or min(eR,eX,eY,P)<0:
        raise ValueError("Positive R, nonnegative errors and on-power are required.")
    if max(eR,eX,eY)==0:
        if not (0<X<Y<R and (R-X)**7<=R**4*(R-Y)**3):
            raise ValueError("Infeasible exact samples for the finite positive model.")
        checked="exact moment feasibility passed"
    else:
        if X+eX<=0 or Y+eY<=0 or X-eX>=Y+eY or Y-eY>=R+eR or X-eX>=R+eR:
            raise ValueError("Error box incompatible with 0<X<Y<R.")
        checked="conditional on at least one admissible model in the error box"
    H=A*R+B*X-C*Y
    err=E*(R+eR)+A*eR+B*eX+C*eY
    return dict(check=checked,estimate_K_W=decimal(H),
        error_bound_K_W=decimal(err),interval_K_W=[decimal(H-err),decimal(H+err)],
        peak_rise_K=[decimal(P*(H-err)),decimal(P*(H+err))])

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    for name,helptext in (("R","DC thermal resistance"),("X","Z(3T/7)"),("Y","Z(T)")):
        a.add_argument("--"+name,required=True,help=helptext+" in K/W")
        a.add_argument("--e"+name,default="0",help="absolute tolerance for "+name+" in K/W")
    a.add_argument("--P",default="1",help="on-power in W")
    try:print(json.dumps(sample(**vars(a.parse_args())),indent=2))
    except (ValueError,ZeroDivisionError) as e:a.error(str(e))
