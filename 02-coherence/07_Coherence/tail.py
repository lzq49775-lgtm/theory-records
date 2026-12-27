"""Exact arithmetic for the infinite tail and common geometric slack.
These are scalar checks, not a formalization of the analytic lemmas.
"""
from fractions import Fraction as Q
from math import factorial

tests = []
def check(ok, name):
    if not ok:
        raise ArithmeticError(name)
    tests.append(name)

pi = Q(22,7)   # strict upper bound, see also constant.py (Machin)
k0 = Q(100)
z = Q('.063')
check(2*pi/k0 < z, "tail angle")
check(2 - 2*z*z/3 > Q('1.997'), "B lower")
check(4*z*z/3 < Q('.006'), "B log derivative")
check(1/(1-z*z/6) < Q('1.01'), "log mesh")
check(sum(Q(10,9)**i/factorial(i) for i in range(5)) > 3, "log 3 upper")
check(Q('.8')/(1-Q('1.01')/k0)<Q('.81'), "bias upper")
x=Q('.81')
check(((1+x*x)/(1-x*x))**2/4 < Q('5.9'), "m log derivative")
check((Q('5.9')+Q('.006'))*Q('1.01') < Q('6.2'), "twice slope difference")
check((Q('1.997')-1)/2 > Q('.498'), "c lower")
check(Q('.498')-Q('3.1')/k0 > Q('.46') and Q('.5')+Q('3.1')/k0 < Q('.54'), "b range")
check(Q('3.1')**2/Q('.46')/Q('1.46') < 15, "defect coefficient")
check(Q('.45')*Q('1.54')-Q('1.45')*Q('.54')*Q('.6')>0, "left root monotonicity")
check(Q('.6')**9 < Q('.8')**20 and Q('.8')*(Q('1.54')-Q('.54')*Q('.6'))<1,"left root bound")
D = Q(1,80)
check(Q('2.017')/13**2 < D and 15/k0**2 < D, "uniform defect")
check(Q('6.2')/k0 < Q('.19'), "upper-side slope")
u = Q('.112')
check(D < u*u, "root of defect")
check(1-D-2*pi*u>Q('.28'), "minimum amplitude")
check(1-2*pi*u/(1-D)>Q('.53')**2, "radial ratio")
check(Q('.28')/18>D and Q('.28')*Q('.76')*13>Q('2.017') and Q('.28')*Q('.60')*k0>15, "missed state")
check((1-Q('.53'))/(1+Q('.53')) < Q('.31'), "angular distance")
check(1/((1-D)*(1-(Q('.31')+u)**2))<Q('1.25'), "length factor")
check((1-D)*Q('.75')/2>Q('.37'), "Fourier lower slope")
check(1/(1-(5*pi/12)**2/6)<Q('1.41'), "tangent derivative")
check(Q('.19')*Q('1.41')<Q('.37'), "strict slope exclusion")
if __name__ == "__main__":
    print(f"PASS {len(tests)} rational comparisons, k >= 100 and all common margins")
    for label in tests:
        print("  "+label)
