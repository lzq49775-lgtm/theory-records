"""Independent lower bound for Q(.0044)/.0044. No external packages."""
from rational import I, S, raw, region, exp, kernel, r, m, b, U, A, pU, RU

C = I('.3175825')
rho = I('.1373')
B = I('1.9')
K = I('.44')
loss = I('.0004945')
eps = K*loss


def deficit(p):
    t = rho-p
    return raw(max(0,t.l),max(0,t.u))


def shifted(p):
    u = deficit(p)
    return C-B*u*u


def check_W(t,s):
    """W>=0 certifies S_h(x)-F'_h(x) <= shifted(price)."""
    l, lp = kernel(t)
    gamma = 1-lp
    p = s*s*gamma
    if p.u<I('.1').l or p.l>I('.16').u:
        return True
    c = shifted(p)
    phi = 1-c/s-s*gamma
    if phi.u <= 0:
        return True
    # T and h enter W monotonically. First try the two scalar lower endpoints.
    Tlo = raw((l / raw(phi.u)-t).l)
    h = t+l*s/(1-s)
    if (Tlo-kernel(r*Tlo-(1-r)*raw(h.l))[0]).l>0:
        return True
    if phi.l <= 0 or t.l <= 0:
        return False
    # Mean-value bound in two variables.
    T = l/phi-t
    j = r*T-(1-r)*h
    jp = kernel(j)[1]
    e = exp(-t)
    Lpp = e*((t-2)+(t+2)*e)/((1-e)*(1-e)*(1-e))
    cp = 2*B*deficit(p)
    Tt = lp/phi - l*s*Lpp*(1+cp)/(phi*phi) - 1
    Ts = -l*(c/(s*s)-(1+2*cp)*gamma)/(phi*phi)
    ht = 1+lp*s/(1-s)
    hs = l/((1-s)*(1-s))
    Wt = (1-r*jp)*Tt+(1-r)*jp*ht
    Ws = (1-r*jp)*Ts+(1-r)*jp*hs
    mt, ms = raw((t.l+t.u)//2), raw((s.l+s.u)//2)
    lc = kernel(mt)[0]
    gm = kernel(-mt)[1]
    T0 = lc/(1-shifted(ms*ms*gm)/ms-ms*gm)-mt
    h0 = mt+lc*ms/(1-ms)
    W0 = T0-kernel(r*T0-(1-r)*h0)[0]
    return (W0 + Wt*(t-mt) + Ws*(s-ms)).l > 0


def split(i):
    mid = (i.l+i.u)//2
    assert i.l<mid<i.u
    return raw(i.l,mid), raw(mid,i.u)


def slope_bound():
    assert (I('.25')*kernel(I(1))[1]-I('.16')).l>0
    assert (kernel(I(-4))[1]-I('.1')).u<0
    assert (RU-I('.1')-shifted(I('.1'))).u<0 and (1-I('.16')-C).l>0
    stack = [(region(-1,4),region(m,r),0)]
    nodes = 0
    depth = 0
    while stack:
        t,s,n = stack.pop()
        nodes += 1
        assert n < 58, (t.fmt(), s.fmt())
        depth = max(depth,n)
        if check_W(t,s):
            continue
        if t.u-t.l > 8*(s.u-s.l):
            stack.extend((part,s,n+1) for part in split(t))
        else:
            stack.extend((t,part,n+1) for part in split(s))
    print(f'W(t,s)>=0 on [-1,4] x [.5,.99] for p in [.1,.16], nodes={nodes}, depth={depth}, C={C.fmt(7)}')


knots = [(I(x),I(y)) for x,y in (
    ('.002','0'),('.006','0'),('.0065','.000129'),('.007','.000177'),
    ('.0075','.00021'),('.008','0'),('.030','0'))]


def p_z(d, beta=I(0)):
    # Stable form of p=K-(delta-eps)/(lambda-1); delta=(1-beta)*d.
    lam = exp(d/C)
    p = K-C*(1-beta-eps/d)*kernel(-d/C)[0]
    delta = d*(1-beta)
    return p, p-delta, lam, delta


def delta_upper(p):
    """Upper bound on max_{x>=U} f(x)-f(U)-p(x-U) by a supporting line."""
    if p.l >= pU.u:
        return I(0)
    def slope(x):
        return 1-(1+b/x)*exp(-b/x)
    lo,hi = U.u,12*S
    assert (slope(raw(hi))-p).u<0
    # The final sign is the certificate. Intermediate points only choose a tangent.
    for _ in range(20):
        mid = (lo+hi)//2
        if slope(raw(mid)).u <= p.l:
            hi = mid
        else:
            lo = mid
    v = raw(hi)
    assert v.l>=U.u and slope(v).u<=p.l
    return v*(1-exp(-b/v))-m*U-slope(v)*(v-U)


def prices():
    d1, d2 = I('.002'),I('.030')
    assert knots[0][0].l==d1.l and knots[-1][0].l==d2.l
    assert knots[0][1].u==0 and knots[-1][1].u==0
    assert all(x.u<y.l for (x,_),(y,_) in zip(knots,knots[1:]))
    assert all(0<=u.l<=u.u<S for _,u in knots)
    z1,z2 = p_z(d1)[1],p_z(d2)[1]
    assert (z1-pU).l>0 and (z2-I('.11')).u<0 and (K-eps-I('.11')-C).l>0
    print(f'z(.002)={z1.fmt(10)}, z(.03)={z2.fmt(10)}, pU={pU.fmt(10)}')
    stack = [(region(x,y),0,x,y,u,v) for (x,u),(y,v) in zip(knots,knots[1:])]
    nodes = depth = 0
    while stack:
        d,n,x,y,u,v = stack.pop()
        nodes += 1
        depth = max(depth,n)
        assert n<40, (d.fmt(),p_z(d)[0].fmt())
        beta = u+(v-u)*(d-x)/(y-x)
        p,z,lam,delta = p_z(d,beta)
        # For beta>0, [z,p] lies left of rho. Use average squared deficit.
        mid = rho-p+delta/2
        J = mid*mid+delta*delta/12
        correction = beta.u==0 or (p.u<rho.l and ((1-beta)*B*J-C*beta).l>0)
        if correction and (p-I('.16')).u<0 and (z-I('.1')).l>0 and ((lam-1)*(1-p)-delta).l>0:
            H = (lam-1)*(K*(U-r)-A)+eps*(U-r)-lam*delta_upper(p)
            if H.l>0:
                continue
        stack.extend((part,n+1,x,y,u,v) for part in split(d))
    print(f'Price path, overload inequality certified on [.002,.030], nodes={nodes}, depth={depth}')
    print('Q(g)/g >=', (1-loss).fmt(7))


if __name__ == '__main__':
    slope_bound()
    prices()
    print('PASS')

