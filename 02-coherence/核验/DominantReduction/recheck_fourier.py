"""Direct complex-amplitude verification of the Fourier path constants.
Uses exact trigonometric phases in mpmath.iv, not the multiplier formula.
"""
from mpmath import iv
from itertools import product
iv.dps=32
pi,si,sq=iv.pi,iv.sin,iv.sqrt
R=iv.mpf
def dot(u,v):
    return u.real*v.real+u.imag*v.imag
def rot(t):return iv.mpc(iv.cos(t),iv.sin(t))
def norm(z):return dot(z,z)
def check(cond,*args):
    if not cond: raise ArithmeticError(args)
def run(n,H,d,D,T,c,c2,a,a2,pad):
    E=pi/n
    R0=1/sq(n)
    t=R(T)/100
    H,d,D,pp=(R(q)/1000 for q in (H,d,D,pad))
    base=[rot(2*j*E)*R0 for j in range(n)]
    l=2*R0*si(E)
    y=sq(19)*l/2
    h=2*(iv.log(y+sq(1+y*y))+y*sq(1+y*y))
    slope=2*sq(19)*sq(1+y*y)
    v2=(slope*l-h)/(l*l)
    check((n-1)*(h-t*R0**2*si(2*E))+pp>0)
    check(sq(t*t+4*v2*v2)-2*v2<R("21.1"))
    check(R0**2*si(E)**2>1-sq(1-D*D))
    # derivatives of H(length)-T*det in the original plane
    lhs=[];rhs=[]
    for j,u in enumerate(base):
        v=base[(j+1)%n]
        lhs.append((u-v)*(slope/l)+1j*t*v)
        rhs.append((v-u)*(slope/l)-1j*t*u)
    check(dot(lhs[0],base[0])<0)
    for k0,ma,mc in [(R(10-n)/10,a,c),(R(1),a2,c2)]:
        weights=[k0]+[(si(H)/si(k*E-H))**2 for k in range(2,n)]
        waves=[[rot(2*j*k*E)*R0 for k in (0,*range(2,n))] for j in range(n)]
        check(sum(weights)/n<(R(mc)/1000)**2)
        for x in product([0,1],repeat=n):
            linear=[x[j]*lhs[j]+x[j-1]*rhs[j-1] for j in range(n)]
            total=0
            for f,w in enumerate(weights):
                A=sum(dot(linear[j],waves[j][f]) for j in range(n))
                B=sum(dot(linear[j],1j*waves[j][f]) for j in range(n))
                total+=w*(A*A+B*B)
            check(total<(R(ma)/100)**2,n,x,total)
    print("PASS direct complex plane gradient",n,T)
if __name__=="__main__":
    run(6,548,193,193,2760,657,730,647,1000,0)
    run(7,486,204,219,2784,637,712,591,878,136)
    run(7,469,160,170,2760,637,712,579,900,0)
