"""A single fixed intermediate type supplies a rigorous witness along the m path."""
from line import (G, b, r, num, seg, price, kernel, hot, increasing_root, S0, dU, exp)


def path():
    # d=-log(1-m), m in [.1,.5]. Test a slightly larger interval.
    lo,hi = num(".10"),num(".70")
    assert S0(dU).l>num(".078").h and (r*exp(num("-2.6"))).h<num(".078").l
    assert hot(num("2.6")).h<290*G
    assert dU.l>lo.h and exp(hi).l>2*G and hi.h<(b/r-1).l
    h = num(9)
    eta = increasing_root(-4,-3,lambda e:hot(e)-h,150)
    n = kernel(eta)
    def response(d):
        u0 = price(d)
        def f(t):
            u,q = kernel(t,True)
            s = (h-t)/(h+u)
            return u0+s*s*q
        return increasing_root(0,8,f,65)
    margin = 10*G
    left = lo
    initial = response(left)
    for k in range(11,71):
        right = num(k)/100
        end = response(right)
        t = seg(end,initial)
        u = kernel(t)
        s = (h-t)/(h+u)
        S = s*(n-u)/(n+t)
        assert t.l>eta.h and t.h<h.l and s.l>(1-exp(-right)).h
        assert S.l>S0(right).h
        margin = min(margin,S.l-S0(right).h)
        left,initial = right,end
    assert left.l==left.h==hi.h
    assert margin>num(".045").h
    print("Price path, 60 closed subintervals, uniform S-K_U above .045")
    print("S-K_U lower bound times 1e8",margin*10**8//G)


if __name__=="__main__":
    path()
