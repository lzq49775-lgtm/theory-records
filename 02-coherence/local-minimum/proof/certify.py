# SPDX-License-Identifier: BSD-3-Clause
"""Interval certificate for quadratic growth at an 18-state boundary point.
Python 3.10+, python-flint 0.9.0. The ordinary replay has no NumPy dependency.
"""
from flint import arb as R, acb as C, arb_mat as Mat, acb_mat as CMat, ctx
from itertools import combinations
from pathlib import Path
import json
from math import comb
ctx.prec=384
ctx.threads=1
N=18
E=[(0,1),(0,9),(0,16),(1,2),(2,3),(2,11),(3,4),(3,12),(4,5),(4,12),(4,13),(4,17),
   (5,6),(5,13),(5,17),(6,7),(6,14),(7,8),(7,15),(8,9),(9,10),(10,11),(10,17),
   (11,12),(12,13),(13,14),(14,15),(15,16),(15,17),(16,17)]
arcs=E+[(j,i) for i,j in E]
m=len(arcs)
eq=5+N-1
B=[[int(i==k)-int(j==k) for i,j in arcs] for k in range(N-1)]
out=Path(__file__).with_name('boundary_center.json')
def need(v,*msg):
    if not v:raise ArithmeticError(msg)
def col(x):return Mat([[v] for v in x])
def eye(n):return Mat([[int(i==j) for i in range(n)] for j in range(n)])
def valstr(v,d=15):return v.str(d)
def entropy(q):
    d=[R(0)]*m;h=Mat(m,m);y=R(0)
    for a in range(m):
        b=(a+len(E))%m;u,v=q[a],q[b]
        need(u>0 and v>0)
        r=(u/v).log()
        y+=u*r/N
        d[a]=(r+1-v/u)/N
        h[a,a]=(1+v/u)/(u*N)
        h[a,b]=-(1/u+1/v)/N
    return y,d,h
def pencil(q):
    M=Mat([[R(8)/N-int(i==j) for j in range(N)] for i in range(N)])
    for (i,j),x in zip(arcs,q):
        M[i,i]+=x;M[i,j]-=x
    return M

def jets(M,k,complexpart=False):
    # Inverse of principal block, padded by zeros in row/column k.
    # Work with g(s) at 0 (k=17) or i (k=4).
    T=CMat if complexpart else Mat
    L=1 if complexpart else 6
    A=T(M)
    if complexpart:
        for i in range(N):A[i,i]+=C(0,1)
    inv=T(A)
    for i in range(N):inv[k,i]=inv[i,k]=int(i==k)
    inv=inv.inv()
    inv[k,k]=0
    unit=T([[int(i==k)] for i in range(N)])
    x=[unit-inv*A*unit]
    y=[unit.transpose()-unit.transpose()*A*inv]
    Z=[inv]
    g=[(unit.transpose()*A*x[0])[0,0]]
    for l in range(1,L):
        x.append(-inv*x[-1])
        y.append(-y[-1]*inv)
        Z.append(-Z[-1]*inv)
        g.append((unit.transpose()*A*x[-1])[0,0]+int(l==1))
    vel=(y[0]*x[0])[0,0]
    x=[u.entries() for u in x];y=[v.entries() for v in y]
    Z=[b.tolist() for b in Z]
    return g,vel,x,y,Z
def gradient(W,L,active=arcs):
    g,vel,x,y,Z=W
    return [[sum(y[l][i]*(x[d-l][i]-x[d-l][j]) for l in range(d+1))
             for i,j in active] for d in range(L)]
def curvature(W,L,weights,complexpart=False):
    g,vel,x,y,Z=W
    ans=Mat(m,m)
    # Assemble the nonsymmetric part of - y^T (dM) R (dM) x at each order.
    for t in range(L):
        for a in range(t+1):
            for b in range(t-a+1):
                c=t-a-b
                u=[x[c][i]-x[c][j] for i,j in arcs]
                for r,(i,j) in enumerate(arcs):
                    z=Z[b]
                    w=y[a][i]
                    for s,(k,_) in enumerate(arcs):
                        term=w*(z[i][k]-z[j][k])*u[s]
                        if complexpart:ans[r,s]-=term.real*weights[0]+term.imag*weights[1]
                        else:ans[r,s]-=term*weights[t]
    return ans+ans.transpose()
def evaluate(pts):
    q=pts[:m];lam=pts[m:]
    M=pencil(q)
    U=jets(M,17);V=jets(M,4,True)
    y,h,T=entropy(q)
    c=V[0][0]
    K=col(U[0][:3]+[c.real,c.imag]+(Mat(B)*col(q)).entries())
    j=gradient(V,1)[0]
    J=Mat(gradient(U,3)+[[a.real for a in j],[a.imag for a in j]]+B)
    P=T+curvature(U,3,lam[:3])+curvature(V,1,lam[3:5],True)
    f=col((col(h)+J.transpose()*col(lam)).entries()+K.entries())
    D=Mat([a+b for a,b in zip(P.tolist(),J.transpose().tolist())]+[a+[0]*eq for a in J.tolist()])
    return f,D,(y,M,U,V,J,P)

def infnorm(A):
    return max(sum(abs(z) for z in row).upper() for row in A.tolist())
def verify():
    s=json.loads(out.read_text())
    need(len(s)==m+eq and len(set(arcs))==60)
    need(all(0<=i<j<N for i,j in E))
    center=[R(t) for t in s]
    rad=R(1)/10**64
    box=[R(t,'1e-64') for t in s]
    f,D,info=evaluate(center)
    inv=D.inv().mid()
    err=infnorm(inv*f)
    fx,DX,info=evaluate(box)
    lip=infnorm(eye(m+eq)-inv*DX)
    need(err<rad/10 and lip<R(1)/10)
    need(err<R('4.53e-78') and lip<R('2.08e-52'))
    print('PASS interval fixed point, dimension',len(s),'radius 1e-64')
    print('center error <=',valstr(err,6),'contraction <=',valstr(lip,6))
    return box,info

def positive(M):
    bounds=[]
    # Unpivoted symmetric LDL using lower triangle, on a symmetric input.
    table=M.tolist()
    for k,row in enumerate(table):
        need(row[k]>0,'pivot',k)
        bounds.append(row[k])
        for i in range(k+1,len(table)):
            g=table[i][k]/row[k]
            for j in range(k+1,i+1):table[i][j]-=g*table[j][k]
    return bounds
def roots(M):
    # Shifted characteristic polynomial in descending order. Exact factors
    # are known only at the fixed point in the enclosure.
    a=list(reversed((-M).charpoly().coeffs()))
    for poly in [[1,7],[1,0,1],[1,0,0,0]]:
        for i in range(len(a)-len(poly)+1):
            for k in range(1,len(poly)):a[i+k]-=a[i]*poly[k]
        need(all(t.contains(0) for t in a[1-len(poly):]))
        a=a[:1-len(poly)]
    need(len(a)==13 and a[-1]>0)
    # Routh recursion for h(s-1), forcing all twelve roots of h into Re s < -1.
    h=a[::-1]
    a=[sum(h[k]*comb(k,i)*(-1)**(k-i) for k in range(i,13)) for i in range(12,-1,-1)]
    row1=a[::2];row2=a[1::2]+[R(0)]
    first=[row1[0]]
    for j in range(12):
        first.append(row2[0])
        need(row1[0]>0 and row2[0]>0)
        row3=[c-b*row1[0]/row2[0] for c,b in zip(row1[1:],row2[1:])]+[R(0)]
        row1,row2=row2,row3
    print('PASS other 12 roots in Re s < -1 (shifted Routh)')
    return first
def main():
    box,(y,M,U,V,J,P)=verify()
    q=box[:m];lam=box[m:]
    need(y>R('1.01713290820') and y<R('1.01713290821'))
    need(min(q)>R('.0023'))
    print('PASS objective',valstr(y,20),'and 30 positive bidirectional pairs')
    # Connectivity and simple pair
    reached={0}
    for k in range(N):reached.update(j for i,j in arcs if i in reached)
    need(len(reached)==N and U[0][3]>0 and abs(V[1])>0)
    evidence={'routh':roots(M)}
    need(infnorm(M)<17 and max(q)<4 and sum(abs(u) for u in lam)<2)
    for W in (U,V):
        need(infnorm(CMat(W[4][0]))<28)
        need(max(abs(u) for u in W[2][0])<2)
        need(sum(abs(u) for u in W[3][0])<13)
    need(44<U[0][3]<45 and abs(U[0][4])<207 and abs(U[0][5])<847)
    need(abs(V[1])>10)
    need(abs(lam[0])<R('.052') and abs(lam[1])<R('.010') and abs(lam[2])<R('.003'))
    print('PASS all pencil, multiplier, resolvent and jet bounds for the explicit neighborhood')
    p=U[0]
    d1=-lam[2]*p[3]
    d2=-lam[1]*p[3]-lam[2]*p[4]
    d3=-lam[0]*p[3]-lam[1]*p[4]-lam[2]*p[5]
    dr=-2*y+lam[4]*V[1].real-lam[3]*V[1].imag
    need(d1>R('.12') and d2>R('.96') and d3>R('1.9') and dr>R('.06'))
    print('PASS reduced linear coefficients',*[valstr(v,13) for v in [d1,d2,d3,dr]])
    evidence['slopes']=[d1,d2,d3,dr]
    evidence['pivots_rank']=positive(J*J.transpose())
    evidence['pivots_curvature']=positive(P+J.transpose()*J-eye(m)/5000)
    print('PASS row rank 22, tangent Hessian > 1/5000')
    pot=lam[5:]+[R(0)]
    unseen=sorted(set(combinations(range(N),2))-set(E))
    both=unseen+[(j,i) for i,j in unseen]
    w=gradient(V,1,both)[0];G=gradient(U,3,both)
    L=[pot[i]-pot[j]+sum(lam[b]*G[b][a] for b in range(3))+lam[3]*w[a].real+lam[4]*w[a].imag
       for a,(i,j) in enumerate(both)]
    checks=[];control=False
    for k,(i,j) in enumerate(unseen):
        a=L[k];b=L[k+len(unseen)]
        # Any tangent works. Use bisection solely for a good tangent point.
        lo=R(-1);hi=R(1)
        for l in range(36):
            t=(lo+hi)/2
            deriv=a-b+4*(t.atanh()+t/(1-t*t))/N
            if deriv>0:hi=t
            else:lo=t
        val=a+b+t*(a-b)+4*t*t.atanh()/N
        lb=val-t*deriv-abs(deriv)
        need(lb>R('.00096'),'missing pair failed',i,j)
        checks.append((lb.lower(),i,j,valstr(lb,10)))
        # The bracket table records [forward grade, reverse grade, dyadic point,
        # slope at that point, value, certified lower bound].
        evidence[f'edge {i} {j}']=[a,b,t,deriv,val,lb]
        if (i,j)==(5,14):
            # Changing BOTH prices by -1/2000 makes the very same direction adverse.
            need(lb>R('.0009622') and val<R('.0009623'))
            need(val-R('.001')<0)
            control=True
    need(len(checks)==123 and control and min(checks)[1:3]==(5,14))
    print('PASS 123 absent pairs both directions, least tangent bound',min(checks)[1:])
    # Unbalanced input and the unconstrained Hessian are genuine negative controls.
    wrong=q[:];wrong[0]+=R('0.0001')
    need((Mat(B)*col(wrong))[0,0]>R('0.00009'))
    need(P[29,29]<R('-.09'))
    print('PASS controls: broken balance, negative ambient curvature, adverse altered price on (5,14)')
    return evidence
if __name__=='__main__':
    data=main()
    ledger=json.loads(out.with_name('enclosures.json').read_text(encoding='utf-8'))
    need(ledger.keys()==data.keys())
    for key,row in data.items():
        need(len(ledger[key])==len(row))
        for v,s in zip(row,ledger[key]):need(R(s).contains(v),key,s)
    print('PASS stored Routh column, 82 pivots, four slopes and 123 tangent records')
