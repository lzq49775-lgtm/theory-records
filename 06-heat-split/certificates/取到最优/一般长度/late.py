"""Independent rational certificate of an explicit failure of all one-rise
donors in the closure, for both n=10^9 budgets. No third-party packages.
The long donor block uses inequalities, not a loop over stages.
"""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Use python without -O")

n=10**9
j=882
m=n-j-3  # d=m+2, total d+j+1=n
t=F("0.01728")
a=F("0.7071")
rho=2*t/(1+t)
q=1-rho
r=2*t*a/(1+t*a)
assert 0<r<rho<1 and m>=2 and j%2==0

# Long block. q^m <= 1/(1+m*rho) by Bernoulli.
err=F(1,10**7)
assert 1/(1+m*rho)<err
TA_lo,TA_hi=1-err,F(1)
PA0=m*rho/(1+rho)
# p_m=PA0 minus two nonnegative terms <1 each. Last term adds <1.
PA_lo,PA_hi=PA0-2,PA0+1
TB=t+(1-t)*r
pB=r*(t+(1-t)*r/2)
bB=2*a/(1+a)/TB
P_lo=PA_lo/TA_hi+pB/TB
P_hi=PA_hi/TA_lo+pB/TB
assert 0<P_lo<P_hi
# Nominal outlet fractions both 1/2. P_lo,P_hi enclose twice P.
lambda_lo=(1/TA_hi+bB)/P_hi
lambda_hi=(1/TA_lo+bB)/P_lo
C_hi=2/((1-t)*P_lo)
g_hi=(1+r/TB)/P_lo
def lamR(s):
    return 2*(1-(1+j*(1-s))*s**j)/j
s0,s1=F("0.9999727492"),F("0.9999727494")
assert lamR(s0)>lambda_hi>lambda_lo>lamR(s1)>0
G_lo=(2*(1-s1**j)/j-g_hi)/(C_hi+(1-s0)/(j*s0))
assert G_lo>F("579.54")

# Exact maximizing t0 for a single rise lies between l and h.
l,h=F("0.22871355"),F("0.22871356")
assert (12*l+3)**2<33<(12*h+3)**2
k0_hi=2*h*(1-l)**2/(1+3*l)
assert 32*(n*k0_hi+1)<27*F("576.17")**3
print("n=10^9. Donor stages",m+2,"receiver stages",j+1)
print("Matched receiver s in (0.9999727492,0.9999727494)")
print("Two-rise donor limit > 579.54, every single-rise donor < 576.17")
print("PASS. Exact fractions. No claim of optimality for the two-rise example.")
