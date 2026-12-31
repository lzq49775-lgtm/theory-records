# SPDX-License-Identifier: BSD-3-Clause
"""Independent full-characteristic-polynomial audit, no imports from the KKT verifier.
A different shift of the stationary eigenvalue, different constraints and multipliers,
and polynomial interpolation of determinants, gradients and Hessians.
"""
from flint import arb as A, arb_mat as M, ctx, acb as C
from pathlib import Path
from itertools import combinations
from math import comb
import json
ctx.prec=430
ctx.threads=1
def ok(x,*why):
    if not x:raise ArithmeticError(why)
def Id(n):
    return M([[int(j==k) for k in range(n)] for j in range(n)])
n=18
# Same ordering, reconstructed from the ring, second path and cross links.
edges=sorted([(i,i+1) for i in range(17)]+[(0,9),(0,16),(2,11),(3,12),(4,12),(4,13),(4,17),(5,13),(5,17),(6,14),(7,15),(10,17),(15,17)])
active=edges+[(j,i) for i,j in edges]
absent=sorted(set(combinations(range(n),2))-set(edges))
directions=active+absent+[(j,i) for i,j in absent]
ok(len(active)==60 and len(directions)==306)
scale=10**9
def read():
    return [A(s,'1.01e-64') for s in json.loads(Path(__file__).with_name('boundary_center.json').read_text())[:60]]
def derivatives(x):
    # A new shift puts the former stationary root at s=-1 in the polynomial.
    L=M([[A(2)/n for j in range(n)] for i in range(n)])-Id(n)
    for r,(a,b) in zip(x,active):
        L[a,b]-=r;L[a,a]+=r
    points=[A(u+1)/10 for u in range(19)]
    V=M([[s**k for k in range(19)] for s in points])
    T=M([[int(k==j) for k in range(19)] for j in range(3)]+
        [[1,0,-1,0]*4+[1,0,-1],[0,1,0,-1]*4+[0,1,0]])
    inv=V.inv()
    data=[];second=[]
    for t in points:
        W=L+Id(n)*t
        det=W.det()/scale
        ok(det>0)
        R=W.inv().tolist()
        d=[R[i][i]-R[j][i] for i,j in directions]
        data.append([det]+[det*y for y in d])
        # Hessian of det at a nonsingular sample by the rank-two determinant lemma.
        H=[]
        for r,(i,j) in enumerate(active):
            H.append([det*(d[r]*d[l]-(R[i][a]-R[j][a])*(R[a][i]-R[b][i])) for l,(a,b) in enumerate(active)])
        second.append(M(H))
    poly=inv*M([[r[0]] for r in data])
    coeff=poly.entries()
    P=T*inv
    rows=(P*M(data)).tolist()
    ok(all(t[0].contains(0) for t in rows))
    ok(all(abs(t[0])<A('1e-12') for t in rows))
    # Independently deflate the known five roots and s=-1 by ascending powers.
    rr=[]
    for i in range(13):rr.append(coeff[i+3]-sum(rr[-3:]))
    ok(rr[0]>0 and abs(rr[-1]*scale-1)<A('1e-13'))
    # P(s-1) tests the full unit margin, not only strict stability.
    h=[sum(rr[k]*comb(k,j)*(-1)**(k-j) for k in range(j,13)) for j in range(12,-1,-1)]
    def entry(i,j):
        k=2*j-i+1
        return h[k] if 0<=k<=12 else A(0)
    for d in range(1,13):
        ok(M([[entry(i,j) for j in range(d)] for i in range(d)]).det()>0,'Hurwitz',d)
    print('PASS independent polynomial and all twelve shifted Hurwitz minors (stationary shift 2)')
    return P,coeff,rows,second
def audit():
    x=read()
    P,coeff,rows,H=derivatives(x)
    constraints=M([line[1:61] for line in rows]+[[int(i==k)-int(j==k) for i,j in active] for k in range(1,n)])
    d=M(60,1)
    W=M(60,60)
    entropy=A(0)
    for i in range(30):
        a,b=x[i],x[i+30]
        e=a.log()-b.log()
        entropy+=(a-b)*e/n
        d[i,0]=(e+(a-b)/a)/n;d[i+30,0]=(-e-(a-b)/b)/n
        W[i,i]=(a+b)/(a*a*n);W[i+30,i+30]=(a+b)/(b*b*n)
        W[i,i+30]=W[i+30,i]=-(a+b)/(a*b*n)
    # At the verified KKT point the projection residual is exactly zero by
    # equivalence of the two regular constraint systems. Recover multipliers afresh.
    J=constraints;R=J.transpose()
    A0=(J*R).inv()*J
    mu=-A0*d
    miss=d+R*mu
    ok(all(t.contains(0) and abs(t)<A('1e-9') for t in miss.entries()))
    z=(M([mu.entries()[:5]])*P).entries()
    for alpha,B in zip(z,H):W+=B*alpha
    normal=R*A0
    proj=Id(60)-normal
    T=proj*W*proj+normal-Id(60)*A('0.00025')
    # Check all leading principal minors, not the augmented Hessian used by the main test.
    L=T.tolist()
    for j in range(1,61):
        ok(M([v[:j] for v in L[:j]]).det()>0,'restricted Hessian',j)
    print('PASS projected Hessian > 1/4000 via 60 leading minors, polynomial stationarity compatible')
    z=C(0,1)
    val=sum(coeff[k]*k*z**k for k in range(1,19))
    slopes=[-sum(mu[b,0]*coeff[3+b-j] for b in range(j,3)) for j in (2,1,0)]
    slopes.append(-2*entropy+val.real*mu[3,0]+val.imag*mu[4,0])
    ok(all(abs(s-A(t))<A('1e-8') for s,t in zip(slopes,['.12031555009','.96931581160','1.94745485145','.06099937458'])))
    print('PASS rederived cluster and frequency coefficients',*[s.str(11) for s in slopes])
    pot=[A(0)]+mu.entries()[5:]
    grad=[sum(rows[k][j+61]*mu[k,0] for k in range(5))+pot[a]-pot[b] for j,(a,b) in enumerate(directions[60:])]
    for a,b in zip(grad[:123],grad[123:]):
        # Polynomial lower bound on edge entropy. Its second derivative is >= 8/n.
        lo=A(-1);hi=A(1)
        for _ in range(26):
            y=(lo+hi)/2
            slope=a-b+sum(8*k*y**(2*k-1)/(n*(2*k-1)) for k in range(1,9))
            if slope<0:lo=y
            else:hi=y
        price=a+b+(a-b)*y+sum(4*y**(2*k)/(n*(2*k-1)) for k in range(1,9))
        ok(price-n*slope**2/16>A('.00096'),'polynomial price')
    print('PASS all absent edge directions using degree-16 lower polynomial and strong convexity')
if __name__=='__main__':audit()
