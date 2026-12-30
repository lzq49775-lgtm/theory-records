"""Independent auxiliary checks for the low-rho structural bound and its scope."""
from geom import F, box, S, sq, angular, tr, need
from verify import atanh

def report(label,x):
    d=10**9
    print(label, x.lo*d//S, -((-x.hi*d)//S), 'units 1e-9')

def direction():
    b0,t0,b1,t1=map(F,('8.5','12.95','12.2','16.046'))
    r=(b1-b0)/(t1-t0)
    need(1<r<F('1.29'))
    for lo,hi,b,t in [(F(1),r,b0,t0),(r,F('1.29'),b1,t1)]:
        print('Trace support',b,t,[angular(n,b,t,True) for n in range(3,12)])
        for a in [lo,hi]:
            gap=(8+F(32,15)-(8*a*a+b-t*a)*F(2,3))/24-F('.32')+F('.11')*(a-1)
            need(gap>0)
            print('rho',a,'excess over affine bound',gap)
    need((8-F(64,15))**2>3)
    need((8+F(32,15))**2<F(32**2,3))

def obstruction():
    C=box(79)/100
    y=box(7)/40
    M=10000
    k=box(28)/11
    s=tr(2,7)[0]
    x=tr(1,7)[0]/tr(1,7)[1]/(1-C/7)
    need(x.lo>0 and x.hi<S)
    H=14*atanh(x)/s+4*C*y*atanh(y)+2*C*y*atanh(C*y/(2*M))
    report('Eleven-state S',H)
    need((H-box(10988)/1000).lo>0 and H.hi<11*S)
    c=C/k
    l=C*y/(2*k).sqrt()
    need((C/(2*k.sqrt())+l).hi<S)
    need((c-1/box(4*M-1)).lo>0 and (c+1/box(4*M-1)).hi<S)
    eps=box(1)/200
    need((C/k.sqrt()+C*y/box(6).sqrt()).hi<S)
    need(4*M==200**2)
    # Use 8/7 instead of 2/sqrt(3) in the directional relaxation.
    need((c+8*l/7).hi<S)
    den=c+8*l/7-eps-box(1)/7
    need(den.lo>0)
    score=sq(1-c+eps)/den
    report('All directions, upper envelope',score)
    need((score-box(21)/10).hi<0)
    ent={};trace={}
    for n in [9,10]:
        t=tr(1,n)[0]/tr(1,n)[1]
        ent[n]=2*n*atanh(t)/tr(2,n)[0]
        trace[n]=(n-2)/(1+tr(2,n)[1])
        report('S_'+str(n),ent[n]);report('M_'+str(n),trace[n])
    p=(H-ent[9])/(ent[10]-ent[9])
    need(p.lo>0 and p.hi<S)
    delta=(1-p)*trace[9]+p*trace[10]-2
    report('Two-cycle interpolation, lower bound',delta)
    need((delta-box(213)/100).lo>0)

if __name__=='__main__':
    direction()
    obstruction()
    print('PASS low-rho direction bound and obstruction')

