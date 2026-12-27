"""Uniform strict gaps outside the contact rectangle, using earlier bounds."""
from common import *
import lower as initial


def outer_price():
    # Reuse the constant C portion of the previous proof on two shorter paths.
    loss=I('.000494')
    eps=K*loss
    assert (K-eps-raw(Q.u)).l>0
    assert (K-eps-I('.11')-C).l>0
    def path(d):
        lam=exp(d/C)
        p=K-C*(1-eps/d)*kernel(-d/C)[0]
        return p,p-d,lam
    assert path(I('.002'))[1].l>pU.u and path(I('.0063'))[1].u<I('.1303').l
    assert path(I('.0078'))[1].l>I('.1272').u and path(I('.030'))[1].u<I('.11').l
    stack=[(region('.002','.0063'),0),(region('.0078','.030'),0)]
    nodes=depth=0
    while stack:
        d,n=stack.pop()
        nodes+=1
        depth=max(depth,n)
        assert n<36,(d.fmt(),n)
        p,z,lam=path(d)
        if p.u<I('.16').l and z.l>I('.1').u and ((lam-1)*(1-p)-d).l>0:
            residual=(lam-1)*(K*R-A)+eps*R-lam*delta_upper(p)
            if residual.l>0:
                continue
        stack.extend((d1,n+1) for d1 in split(d))
    print(f'Exterior price path: nodes={nodes}, depth={depth}; guaranteed >= .999506 g.')


def outer_type():
    # For h outside H, repeat check_W with the constant bound C1.
    # Only the imported module in this process is temporarily parameterized.
    assert (RU-raw(V.l)-C1).u<0 and (1-raw(V.u)-C1).l>0
    stack=[(region(-1,4),region(m,r),0)]
    nodes=depth=0
    oldC,oldB=initial.C,initial.B
    try:
        initial.C,initial.B=C1,I(0)
        while stack:
            t,s,n=stack.pop()
            nodes+=1
            depth=max(depth,n)
            assert n<60,(t.fmt(),s.fmt(),n)
            l,lp=kernel(t)
            v=s*s*(1-lp)
            if v.u<V.l or v.l>V.u:
                continue
            h=t+l*s/(1-s)
            if inside(h,H) or initial.check_W(t,s):
                continue
            if t.u-t.l>8*(s.u-s.l):
                stack.extend((d,s,n+1) for d in split(t))
            else:
                stack.extend((t,d,n+1) for d in split(s))
    finally:
        initial.C,initial.B=oldC,oldB
    print(f'Exterior type slope: nodes={nodes}, depth={depth}; C1={C1.fmt(6)}.')


if __name__=='__main__':
    initial.slope_bound()
    outer_price()
    outer_type()
    print('PASS')
