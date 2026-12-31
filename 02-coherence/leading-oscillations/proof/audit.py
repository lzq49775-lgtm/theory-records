"""Diagnostics only. Direct complex scalars, reflection, potentials, and damaged inputs.
Needs NumPy in addition to python-flint. Does not participate in the theorem."""
from pathlib import Path
import json
import verify as v
from geometry import require
import numpy as np
from math import sin,cos,pi,sqrt,asinh,atanh
rng=np.random.default_rng(1317)
def check(b):
    if not b:raise ArithmeticError
def close(a,b):
    global worst
    err=abs(a-b)/(1+abs(a)+abs(b))
    worst=max(worst,float(err))
    check(err<1.e-10)
def matrix_test(row):
    global seen
    data,ints=row
    n,v0,v1,m0,m1,t0,t1,aug,r,low,length=data
    v0,v1,m0,m1,cm,width=np.array([v0,v1,m0,m1,low,length])/1000
    T,d,ell,_,_=map(float,v.tab[n])
    lam,eta,p,q,s,j,dn,dp=np.array(ints[:8])/1e8
    idx=8;weights={}
    for typ in ([1,2,3] if aug else [0]):
        for sign in (-1,1):
            for active in (0,1):
                for x,b in v.grid(r):
                    nw=5+3*aug+2*(typ==3)
                    weights[typ,sign,active,float(x)]=np.array(ints[idx:idx+nw])/1e8
                    idx+=nw
    check(len(ints)==idx)
    e=pi/n; l=2*sin(e)/sqrt(n); y=sqrt(23)*l/2
    U=4*asinh(y)/l; V=2*(y*sqrt(1+y*y)-asinh(y))/l**2
    k=(n+aug)*(11-n-aug)/11
    def pd(mat,header,typ,sign,active,X,ct,rho,t):
        global seen
        seen+=1
        X,ct,rho,t=map(float,(X,ct,rho,t))
        coeff=weights[typ,sign,active,X]
        f=rng.normal(size=19)
        c=f[0]
        Z=f[1::2]+1j*f[2::2]
        out=Z[n-2:];w,o=out[:2]
        z=np.fft.ifft(np.r_[-out.sum()/sqrt(n),c,Z[:n-2]])*sqrt(n)
        N=np.linalg.norm(np.r_[z,out])**2
        vv=np.linalg.norm(out)**2
        step=np.roll(z,-1)-z
        area=(z.conj()*np.roll(z,-1)).imag
        P=vv+(np.linalg.norm(np.roll(z,-1)-np.exp(2j*e)*z)**2/(4*sin(e)**2)
              +ell*(cos(e)*np.linalg.norm(step)**2/4-sin(e)*area.sum()/2)/sin(e))
        E=step*(-1j)*np.exp(-1j*(2*np.arange(n)+1)*e)
        g=V*abs(step)**2+U/(2*width)*E.imag**2-t*area
        D=g.sum()+n*l*U*(c*c+cm/(1+cm)*(N-c*c))
        h=g+U*c*(E.real-l*c)/ct
        phi=np.mean(np.r_[0,np.cumsum(h[:-1])])-(n-1)*(D+sum(h))/(2*n)
        if typ==2:phi=0
        if typ==3:
            diff=z[0]-o
            theta=complex(*coeff[-2:])
            phi+=t*(z[0].conjugate()*o).imag-V*abs(diff)**2-U*(theta.conjugate()*diff).real*c/ct
        # Reverse the readings back to the unreflected physical coordinates.
        if sign<0:
            z=np.roll(z[::-1],1).conj()
            w=w.conjugate();o=o.conjugate();phi=-phi
        u=z[0] if typ<2 else o
        H=complex(p,q)*sum(z)/sqrt(n)+complex(s,j)*(np.fft.fft(z)[2]/sqrt(n)).conjugate()
        x=sign*X
        # Evaluate the action of the original generator on one crossing.
        L=(((23+1j*t)*u).conjugate()*(1+x)*(u-w)+((lam+1j*(t+eta))*w).conjugate()*(1-x)*(w-u)).real
        L-=x*(23*abs(u)**2-lam*abs(w)**2)
        L-=2*(H.conjugate()*((1-x)*u-(1+x)*w)).real+2*x*phi
        cost=max(sum(4*((2*i)*(a/r)**(2*i-1)*X/(2*i-1)-(a/r)**(2*i)) for i in range(1,5)) for a in range(r+1))
        L+=N*(cost+x*(dp if active else dn))
        A=(1/k+.899*X/sqrt(k))/(.336-.18*(rho-1.25))
        vo=vv-aug*abs(o)**2
        rhs=(11*rho**2*N+((23-1j*t)*(N-vo)+(lam-1j*(t+eta))*vo
             -2*H.conjugate()*(sum(z)+aug*o))*(1-1j*rho)).real
        val=L-active*A*rhs
        C=[d*P-(t-T)*N,D,vv-v1*v1*N,v0*v0*N-vv,abs(w)**2-m1*m1*N]
        if aug:C+=[abs(w)**2-abs(o)**2,m0*m0*N-abs(o)**2,abs(o)**2-m1*m1*N]
        val+=np.dot(coeff[:len(C)],C)
        mat=np.array(mat.tolist(),float)
        close(f@mat@f,val)
    v.pd=pd
    v.verify(row)
def bad(func,*args):
    try:func(*args)
    except ArithmeticError:return
    raise ArithmeticError('accepted damaged certificate')
def raw_test():
    # Build balanced networks, check all contributions before any inequality.
    for _ in range(100):
        K=np.zeros((11,11))
        for j in range(9):
            t=rng.permutation(11)
            K[t,np.roll(t,-1)]+=rng.uniform(0,1)
        L=rng.exponential(size=(11,11));K+=L+L.T
        np.fill_diagonal(K,0);np.fill_diagonal(K,-K.sum(1))
        z=rng.normal(size=11)+1j*rng.normal(size=11);z-=z.mean()
        n=int(rng.integers(1,11));H=complex(*rng.normal(size=2))
        R=np.r_[[23+31j]*n,[5+19j]*(11-n)]
        y=R*z;y[:n]-=2*H
        left=-np.vdot(y,K@z).real
        right=0
        for i,j in zip(*np.triu_indices(11,1)):
            b=(K[i,j]+K[j,i])/2
            x=(K[i,j]-K[j,i])/(2*b)
            a,d=R[i],R[j];u,w=z[i],z[j]
            right+=b*(a.real*abs(u)**2+d.real*abs(w)**2
                     -((1+x)*a.real+(1-x)*d.real)*(u.conjugate()*w).real
                     +((1-x)*d.imag-(1+x)*a.imag)*(u.conjugate()*w).imag)
            if i<n<=j:right-=2*b*(H.conjugate()*((1-x)*u-(1+x)*w)).real
        close(left,right)
if __name__=='__main__':
    worst=0;seen=0
    raw_test()
    data=json.loads(Path(__file__).with_name('matrices.json').read_text())
    bad(v.coverage,data[1:])
    bad(v.checkrow,7,32150,999,1)
    bad(v.pd,v.M(19,19))
    print('PASS rejection of missing box, false local constants, zero matrix')
    print('PASS raw balanced networks',100,'relative discrepancy',worst,flush=True)
    for row in data:matrix_test(row)
    print('PASS scalar reconstructions',seen,'maximum normalized discrepancy',worst)
