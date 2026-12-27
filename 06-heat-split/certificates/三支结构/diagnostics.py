"""Optional 80-digit finite differences via direct x-response. Not used to certify inequalities."""
from decimal import Decimal as D, getcontext
from common import I, S, geometry, Q
from local import chart
getcontext().prec=80
r=D('.99')
b=D(100).ln()
U=b/D(2).ln()
R=U-r
K=D('.44')
A=U/2-r
step=D('1e-16')


def root(fun,a,c):
    lo,hi=D(a),D(c)
    assert fun(lo)>0>fun(hi)
    for _ in range(235):
        mid=(lo+hi)/2
        if fun(mid)>0:
            lo=mid
        else:
            hi=mid
    return (lo+hi)/2


def state(h,v):
    xi=root(lambda t:99*t/(t.exp()-1)-t-h,3,4)
    k=h+xi
    def branch(x):
        y=k/x-h
        e=(-y).exp()
        f=k/(h+y/(1-e))
        return f,(f/x)**2*(1-e-y*e)/(1-e)**2
    x=root(lambda x:branch(x)[1]-v,'1.45','1.95')
    j=(x-r)/(branch(x)[0]-r-v*(x-r))
    return j,h-k/x,xi


def prices(p,q):
    x=root(lambda x:1-(1+b/x)*(-b/x).exp()-p,6,8)
    T=x*(1-(-b/x).exp())-r-p*(x-r)
    l=(q*R-A)/(R*(K-p)-T)
    return q-l*(K-p),l.ln()


def compare(intervals,values):
    return max(abs(D(x.l+x.u)/(2*S)-y) for x,y in zip(intervals,values))


def main():
    err=D(0)
    for h in map(D,['8.8','9.42449','9.9']):
        for v in map(D,['.127','.132','.137']):
            j,t,xi=state(h,v)
            x=state(h-step,v)[0]
            y=state(h+step,v)[0]
            jv=(state(h,v+step)[0]-state(h,v-step)[0])/(2*step)
            err=max(err,compare(geometry(I(str(t)),I(str(xi))),
                        [j,(y-x)/(2*step),(x+y-2*j)/step**2,jv]))
    q=D(Q.u+Q.l)/(2*S)
    for p in map(D,['.135','.13573881','.1365']):
        z,l=prices(p,q)
        zl,ll=prices(p-step,q)
        zr,lr=prices(p+step,q)
        err=max(err,compare(chart(I(str(p)),I(str(q))),[z,l.exp(),
             (lr-ll)/(2*step),(lr+ll-2*l)/step**2,(zr-zl)/(2*step),(zr+zl-2*z)/step**2]))
    print(f'Diagnostics only: 9 geometry points and 3 price points, max absolute difference {err:.3E}.')
    assert err<D('1e-18')
    print('PASS')


if __name__=='__main__':
    main()
