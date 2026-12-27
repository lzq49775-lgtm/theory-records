"""Regression tests for errors in all 32 readings and in diameters."""
import random
import math
from robust import Q, V, M, demo, bound, observed_means, readings, require, out


def oracle(truth):
    v = sum(w*z**3 for z,w in truth)
    lo = Q(0)
    unit = 10**40
    for z,w in truth:
        x = (z*z-Q(1,4))**3
        n = math.isqrt(x.numerator * unit**2 // x.denominator)
        lo += w*Q(n,unit)
    return lo/v, (lo+Q(1,unit))/v


x = demo()
for low,high,rad in [(0,'1e-6',0),('1e-6','1e-6',0),('1e-6','1e-6','1e-5'),
                      ('1e-6','1e-6','1e-4'),('1e-6','1e-6','1e-3')]:
    a,b = bound(x,low,high,rad)
    print(low,high,rad,out(a,False,12),out(b,True,12),out((b-a)*500000,True,6))

rng = random.Random(20261227)
for i in range(60):
    n = rng.randrange(1,15)
    weights = [rng.randint(1,300) for _ in range(n)]
    truth, measured = [], []
    rad,low,high = Q(1,10**rng.randrange(2,7)),Q(1,10**rng.randrange(4,9)),Q(1,10**rng.randrange(3,8))
    for mass in weights:
        z = Q(rng.randint(50000,150000),100000)
        if i in (0,1):
            z = Q(2*i+1,2)
        moves = [1,-1] if i%3==0 else ([1] if i%3==1 else [-1])
        raw = max(Q(1,2),min(Q(3,2),z+rng.choice(moves)*rad))
        truth.append((z,Q(mass,sum(weights))))
        measured.append((raw,Q(mass,sum(weights))))
        v=readings(raw,32,"cheb")
        require(sum(c*u for c,u in zip(V,v))==M*raw**3,"volume polynomial")
    y = [x+rng.choice((-1,1))*(low if j<=3 else high)
         for j,x in enumerate(observed_means(measured),1)]
    a,b = bound(y,low,high,rad)
    l,r = oracle(truth)
    require(a <= l and min(r,Q(1)) <= b,"missed a perturbed spectrum")
print("PASS 60 volume-normalized examples, including support endpoints.")
