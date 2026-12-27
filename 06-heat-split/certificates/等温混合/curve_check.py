"""Exact outward checks of both CSV data sets used in EqualOutlets, Fig. 1.
Python >=3.10, standard library only. Decimal is used to *guess* centers.
The checks themselves use the independent interval engine in 等温界/verify.py.
"""
import csv
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
spec = spec_from_file_location("outlet_intervals", BASE / "等温界" / "verify.py")
v = module_from_spec(spec)
spec.loader.exec_module(v)
Q, I, iv, check = v.Q, v.I, v.iv, v.check


def rows(name):
    with (BASE / "fig" / name).open("r", newline="", encoding="utf-8") as fp:
        return list(csv.reader(fp))


def growth(a):
    # 0 < a < 8. v.exp has a certified remainder on [-1,1].
    z = v.exp(-a/8)
    for _ in range(3):
        z = z*z
    return z


def unrestricted():
    names, *data = rows("outlet.csv")
    check(names == ["nominal_cold_rise","supremum_gain"], "unrestricted header")
    expected = {F(j,1000) for j in range(1,1000)}
    check(len(data)==1000 and all(F(a[0])<F(b[0]) for a,b in zip(data,data[1:])),
          "abscissa count and monotonicity")
    extra = {F(a) for a,_ in data} - expected
    check(len(extra)==1 and abs(extra.pop()-F("0.720432194319826732"))<F(1,10**16),
          "unrestricted sampling grid and peak")
    worst = 0
    for a,b in data:
        r = iv(a)
        center = iv(str(-(1-D(a)).ln()))
        h = Q//10**64
        z = center+I(-h,h)
        check(z.lo>0 and z.hi<8*Q and
              (growth(I(z.lo,z.lo))-(1-r)).lo > 0 and
              (growth(I(z.hi,z.hi))-(1-r)).hi < 0, "log enclosure")
        t = z/r
        g = (1-r)/r*(1-t*growth(t-1))
        worst = max(worst, (g-iv(b)).mag())
    check(worst<Q//10**16, "unrestricted gain column")
    print("PASS. Unrestricted curve: 1,000 gains, absolute error < 1e-16.")


def guess(row,d):
    # Untrusted Newton solve. Recover the three variables of (7) from the CSV.
    def L(z):
        return z/(1-(-z).exp())

    def term(s,l,x):
        t = L(s*d)*x
        z = s*(t-d)
        e = (-z).exp()
        a = (L(z)-L(-s*d))/(s*t)
        b = (1-(1+z)*e)/(1-e)**2
        h = 1+l+s*l*x*a
        p = s*a*(1+l)*(1+s*l*x)/h
        return (p,p*((b-a)/a+s*l*x/(1+s*l*x)-s*l*x*b/h),
                p*(l/(1+l)+s*l*x/(1+s*l*x)-(l+s*l*x*a)/h))

    def grad(l,x,y):
        p,px,pu = term(1,l,x)
        q,qy,qu = term(-1,l,y)
        return (1/(1+l)+(pu+qu)/(p+q),y/(x+y)+px/(p+q),x/(x+y)+qy/(p+q))

    l = 1/D(row[2])-1
    t = [l,(1/D(row[5])-1)/l,(1-1/D(row[4]))/l]
    e = D("1e-37")
    for _ in range(4):
        b = grad(*t)
        a = [[] for _ in range(3)]
        for j in range(3):
            u,z = t[:],t[:]
            u[j] += e
            z[j] -= e
            for i,(p,q) in enumerate(zip(grad(*u),grad(*z))):
                a[i].append((p-q)/(2*e))
        for i in range(3):
            a[i].append(b[i])
        for i in range(3):
            a[i] = [c/a[i][i] for c in a[i]]
            for j in range(3):
                if j!=i:
                    a[j] = [c-a[j][i]*p for c,p in zip(a[j],a[i])]
        t = [p-a[i][3] for i,p in enumerate(t)]
    return tuple(iv(str(z)) for z in t)


def band():
    names,*data = rows("outlet_band.csv")
    check(names==["factor_c","log_c","nominal_cold_rise","receiver_weight",
                   "receiver_relative_flow","donor_relative_flow","maximum_gain"] and
          len(data)==41 and all(len(row)==7 for row in data), "band data")
    # c=1 is degenerate; only the plotted continuous limiting convention is checked.
    a = F(data[0][2])
    check(tuple(map(F,data[0]))==(1,0,a,F(1,2),1,1,0) and
          0<a-F(1,10**15)<a+F(1,10**15)<1 and
          (1/(1-a+F(1,10**15))-1)**2 < 6 < (1/(1-a-F(1,10**15))-1)**2,
          "continuous limit at c=1")
    base = v.log_sqrt_two()
    previous = iv(0)
    worst = 0
    for i,row in enumerate(data[1:],1):
        v.d = d = base*i/40
        check(d.lo>8*Q//1000 and d.hi<=base.hi, "band domain")
        seed = guess(row,(D(i)*D(2).ln())/80)
        g, grad = v.model(*seed)
        check((g-iv("0.0088")*d*d).lo>0 and
              sum(z.mag() for z in grad)<Q//10**90, "center tests")
        # At all points of this convex log-superlevel, S<=d/3 and x,y<1
        # imply min(lambda,x,y)>.0264 d. Thus each Hessian block has
        # eigenvalues > (.0264*.008)^2/(27*100*1000) > 1e-15.
        # Log-distance to the unique maximum < 1e-75 (README). Enlarge.
        l,x,y = (z+I(-Q//10**70,Q//10**70) for z in seed)
        check(0<l.lo<=l.hi<Q and min(x.lo,y.lo)>0 and
              (2*d-v.L(d)*x).lo>0 and (2*d-v.L(-d)*y).lo>0, "feasible box")
        g, grad = v.model(l,x,y)
        check(all(z.lo<=0<=z.hi for z in grad) and previous.hi<g.lo, "optima")
        c = v.exp(d)
        r = 1/(1+l)
        w = x*(1-l*y)/(x+y)
        uR,uD = 1/(1-l*y),1/(1+l*x)
        actual = [c,d,r,w,uR,uD,g]
        worst = max(worst,*( (z-iv(b)).mag() for z,b in zip(actual,row,strict=True) ))
        check((g-iv(row[-1])).mag()<Q//10**17,"gain column")
        previous = g
    check(worst<Q//10**15, "finite-band CSV")
    print("PASS. c=1 limit and 40 nonzero bands. All 7 columns within 1e-15.")
    print("c=sqrt(2), maximum relative gain in percent",100*previous)
    print("PASS. All positive-band gradients < 1e-90 at refined centers; "
          "40 gain data errors < 1e-17.")


if __name__=="__main__":
    with localcontext() as ctx:
        ctx.prec = 132
        unrestricted()
        band()
