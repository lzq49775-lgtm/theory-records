"""Independent local numerical check using physical flow ratios and unscaled objectives.
Requires mpmath. Does not import any project library; output is not an interval proof.
"""
from mpmath import mp
from pathlib import Path
if not __debug__: raise SystemExit('Remove -O.')
mp.dps=92
num=mp.mpf
r=num('.99')
b=mp.log(100)
def N(t): return t/mp.expm1(t) if t else mp.one
def f(X): return -X*mp.expm1(-b/X)
def P(X): return 1-(1+b/X)*mp.exp(-b/X)
def R(X): return (f(X)-r)/(X-r)
def U(m): return -b/mp.log1p(-m)
def D(m,X): return (m*U(m)-r)/(X-r)
def stiff(m,X): return D(m,X)/(R(X)-P(X))
def hk(e):
    k=99*N(-e)
    return e+k,k
def F(e,x):
    h,k=hk(e)
    return k/(h+N(h-k/x))
def p(e,x): return mp.diff(lambda y:F(e,y),x)
def cmpcap(e,x,c,m,X):
    return m*c-r-stiff(m,X)*(F(e,x)-r-P(X)*(x-r))
def ceqs(e,x,c,m,X):
    z=mp.diff(lambda u:F(u,c),e)/(m-p(e,c))
    return (F(e,c)-m*c,p(e,x)-P(X),cmpcap(e,x,c,m,X),
            m*z-stiff(m,X)*mp.diff(lambda u:F(u,x),e))
def data(e,x,Z,m,K):
    S=(F(e,x)-r)/(x-r)
    w=(K-R(Z))/(S-R(Z))
    y=x+(1-w)/w*(Z-U(m))*(x-r)/(Z-r)
    return w,y,S
def W(e,x,Z,m,K):
    w,y,S=data(e,x,Z,m,K)
    return (1-w)*D(m,Z)+w*(F(e,y)-r)/(x-r)
def feqs(e,x,Z,m,K,level):
    # Differentiate with Z determined by f'(Z)=F_h'(x).
    wz=mp.diff(lambda z:W(e,x,z,m,K),Z)/mp.diff(P,Z)
    de=mp.diff(lambda u:W(u,x,Z,m,K),e)+wz*mp.diff(lambda u:p(u,x),e)
    dx=mp.diff(lambda u:W(e,u,Z,m,K),x)+wz*mp.diff(lambda u:p(e,u),x)
    return p(e,x)-P(Z),W(e,x,Z,m,K)-level,de,dx
def joint(a,x,c,d,y,Z,m,X):
    return ceqs(a,x,c,m,X)+feqs(d,y,Z,m,R(X),D(m,X))
def show(name,z,n=66): print(name,mp.nstr(z,n))
def primaries():
    proposal=tuple(map(num,['-2.67258','1.434','3.307','-2.74391','1.49','12.55','.34999','11.558']))
    sol=tuple(mp.findroot(joint,proposal,tol=num('1e-82'),maxsteps=16))
    residual=max(map(abs,joint(*sol)))
    assert residual<num('1e-80')
    a,x,c,d,y,Z,m,X=sol
    K=R(X)
    w,Y,S=data(d,y,Z,m,K)
    assert 1<x<c and 0<w<1 and 1<y<Y and F(d,Y)/Y>m and Z>X>U(m)
    jump=stiff(m,X)-mp.diff(lambda g:W(d,y,Z,m,g),K)
    for name,z in [('max residual',residual),('m',m),('K',K),('g',K/100),('v',b/X),
                   ('h cap',hk(a)[0]),('h flow',hk(d)[0]),('p cap',P(X)),
                   ('p flow',P(Z)),('z flow',p(d,Y)),('slope drop',jump)]:
        show(name,z)
    assert num('.349990852815532356537871222072607146079835514552967964038999')<m<num('.349990852815532356537871222072607146079835514552967964039000')
    # Follow the two stationary zero loci and the extrapolated corner separately.
    def curves(q):
        _,_,_,u=mp.findroot(lambda a1,x1,c1,v:ceqs(a1,x1,c1,q,v),(a,x,c,X))
        def stationary(line):
            def equations(d1,y1,Z1,v):
                target=stiff(q,u)*(R(v)-P(u)) if line else D(q,v)
                return feqs(d1,y1,Z1,q,R(v),target)
            return R(mp.findroot(equations,(d,y,Z,X))[-1])
        return R(u),stationary(False),stationary(True)
    step=num('1e-20')
    low,high=curves(m-step),curves(m+step)
    left,right,continuation=[(h-l)/(2*step) for l,h in zip(low,high)]
    # Compute curvature via second central differences along two analytic continuations.
    jump2=(low[2]+high[2]-low[1]-high[1])/step**2
    for name,z in [('K left derivative',left),('K right derivative',right),
                   ('corner left derivative',continuation),('linear coefficient',left-right),
                   ('corner left minus right second derivative',jump2),
                   ('segment at m_c-10^-20 divided by 10^-20',(low[2]-low[0])/step)]:
        show(name,z,34)
    assert abs(continuation-right)<num('1e-35')
    assert abs(left-right-num('.29783872508252402708391607385'))<num('6e-29')
    assert abs(jump2-num('3.42199851026781177366998032215'))<num('6e-29')

def witnesses():
    src=Path(__file__).resolve().parent.parent/'临界下限'
    for cap,filename,lo,hi in [(True,'slabs.txt',10**14,349990852300000),
                           (False,'suffix.txt',349990853300000,5*10**14)]:
        count=0; margins=[]
        for line in (src/filename).read_text(encoding='utf-8').splitlines():
            l,u,v,a,t=map(int,line.split())
            assert l==lo<u<=hi
            lo=u;count+=1
            l,u,v=[num(z)/10**15 for z in (l,u,v)]
            a,t=[num(z)/10**12 for z in (a,t)]
            h,k=hk(a); x=k/(h-t);X=b/v;S=(F(a,x)-r)/(x-r)
            assert h>0 and 1<x and X>U(l)
            if cap:
                c=mp.findroot(lambda z:F(a,z)-l*z,k/(l*h))
                assert c>1 and S>R(U(u))
                margin=(u*U(u)-r)*(F(a,x)-r-P(X)*(x-r))/((f(X)-r)-P(X)*(X-r))-(l*c-r)
            else:
                Z=mp.findroot(lambda z:P(z)-p(a,x),X*1.15)
                assert Z>X and S>R(X) and F(a,x)>u*x
                margin=D(u,X)-W(a,x,Z,u,R(X))
            assert margin>0
            margins.append(margin)
        assert lo==hi and count==(310 if cap else 460)
        print(filename, count,'witnesses, minimum unscaled margin',mp.nstr(min(margins),18))
if __name__=='__main__':
    primaries()
    witnesses()
    print('PASS: direct physical equations, local continuations and all slab witnesses. Numerical checks only.')
