"""Check the rounded scalar comparisons used in Explicit.md with exact rationals.

This checks elementary arithmetic only. The inequalities leading to these
comparisons are proved in the two accompanying mathematical notes.
"""
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
import json
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run this check without -O or -OO")
with redirect_stdout(StringIO()) as stream:
    run_path(str(Path(__file__).resolve().parents[2] / "07_Coherence" / "constant.py"),
             run_name="__main__")
cert = json.loads(stream.getvalue())
assert F(".79") < F(cert["x_star"][0]) < F(cert["x_star"][1]) < F(".80")
assert F(".18") < F(cert["C_star"][0]) < F(cert["C_star"][1]) < F(".19")
print("x_star and C_star checked against the rational root certificate")

t = F(1,10**50)
eps = 10**10*t
eta = 10**20*t  # uniform upper bound for epsilon^2/t
clow = F(".18")
pi_max = F(22,7)
assert eta <= F(1,10**30)
assert 1/(3*(clow-eps**2)) < 2
assert 1/clow < 6 and 3*2/clow < 36
assert 6*eps+6 < 7
assert 2*(12 + 36/F(".7")**2) < 300
eq_min = 1-150*eps**2
assert 4*(1+eps)**3/3 < 4
# z_c/(t/pi) = xi*(y/t)/(E q)^2, difference from x_star divided by eps
assert (7*(1+eps)+F(".8")*(1+300*eps))/eq_min**2/3 < 5
assert F(".79")/pi_max - 5*eps > F(".1")
assert F(".8")/3 + 5*eps < 1
assert 10/eq_min**2 <= 20
assert (36+300)*20 < 10**4
assert 10**4*eta <= F(1,10**26)
assert 20*(50*eta+8*t**2) < F(1,10**12)
assert F(".02")**4*8 < (F(".2")-F(1,10**6))**6
assert F(".75")**2 > (F(".7")+F(1,10**6))**3
assert 2*(36+300)/F(".75") < 1000
assert 1000/F(".75")**2 < 2000
assert 5+2000*eps/(1-6*eps**2) < 6
assert 6*pi_max+16 < 100
assert 24*eta < F(1,50) < F(".49")/20
print("Single-cycle margins in E1 checked")

mlo,mhi = F("1.99"), F("2.01")
assert (4*mhi+1)/(27*mlo**2) < 1
assert (1+mlo)/3 > F(1,2)
assert F(7*2) <= 4**2
a = F(".7")
assert (2/a + 4*6/a**2 + 60/a**2 + 2*6**2/a**3)/3 < 500
assert 6/a + 60/a + 6**2/a**2 < 200
assert pi_max/12 < F(1,3)
assert 500//2+8 < 300 < 100**2
assert 100*(10*100) <= 10**5
assert 250*(10**5)**2+8 < 10**13 < (10**9)**2
assert 200*10**5 < 10**9
assert 2-200*10**5*t > F(5,3)
assert 10*10**9*t == eps
print("Both supporting-line parameter ranges checked; rho >= 10^50 is sufficient")
