"""Integer arithmetic, Gaussian integer Taylor disks and rational entropy bounds."""
from pathlib import Path
from math import comb
from fractions import Fraction as F
import json
def need(b):
    if not b:raise ArithmeticError
D=10**6
radius=1000
def rates(n,edges):
    K=[[0]*n for _ in range(n)]
    linked={0}
    L=R=0
    for i,j,a,b in edges:
        need(all(type(x)==int for x in [i,j,a,b]) and 0<=i<j<n and min(a,b)>0 and K[i][j]==0)
        K[i][j]=a; K[j][i]=b
        K[i][i]-=a; K[j][j]-=b
        x=F(abs(a-b),a+b)
        s=sum(x**(2*k+1)/(2*k+1) for k in range(33))
        L+=2*abs(a-b)*s
        R+=2*abs(a-b)*(s+x**67/(67*(1-x*x)))
    for _ in range(n):
        linked.update([j for i in linked for j in range(n) if K[i][j]>0])
    need(len(linked)==n and not any(map(sum,K)) and not any(map(sum,zip(*K))))
    return K,L/n,R/n
def polynomial(K):
    n=len(K);a=[1]
    P=K; tr=[]
    for k in range(1,n+1):
        tr.append(sum(P[i][i] for i in range(n)))
        q,r=divmod(-sum(a[i]*tr[k-i-1] for i in range(k)),k)
        need(r==0);a.append(q)
        if k<n:P=[[sum(x*y for x,y in zip(row,col)) for col in zip(*K)] for row in P]
    need(a[-1]==0 and a[-2]!=0)
    return a[-2::-1]
def disks(p,centers):
    m=len(p)-1
    need(m==len(centers))
    for idx,(x,y) in enumerate(centers):
        need(type(x)==int and type(y)==int and x*x+y*y>radius**2)
        need([x,-y] in centers)
        for u,v in centers[:idx]:need((x-u)**2+(y-v)**2>4*radius**2)
        U=[]
        for j in range(m+1):
            a=b=0
            for k in range(m,j-1,-1):
                a,b=x*a-y*b+comb(k,j)*p[k]*D**(m-k),y*a+x*b
            U.append((abs(a)+abs(b))*radius**j)
            if j==1:lower=max(abs(a),abs(b))*radius
        need(lower>U[0]+sum(U[2:]))
def show(name,l,h):
    s=10**10
    print(name,'[',int(l*s),' ,',int(h*s)+1,'] / 10^10')
def run():
    obj=json.loads(Path(__file__).with_name('net22.json').read_text())
    N=obj['N']; need(N==22)
    edges=obj['rates']; C=obj['centers']
    K,l,h=rates(N,edges)
    disks(polynomial(K),C)
    x,y=C[0]; y=abs(y)
    need(C[1][0]==x and abs(C[1][1])==y and y>radius)
    a,b=F(-x-radius,D),F(-x+radius,D)
    w,v=F(y-radius,D),F(y+radius,D)
    c,d=F(-max(z[0] for z in C[2:])-radius,D),F(-max(z[0] for z in C[2:])+radius,D)
    need(a>0 and c>b and w/b>F(5,4) and h*b<w*w)
    print(N,'states,',len(edges),'edges, balanced, connected, bidirectional')
    print('All nonzero roots in disjoint disks, radius',F(radius,D))
    for u,t in C:print(u,t,'/ 10^6')
    show('sigma',l,h);show('r',a,b);show('omega',w,v);show('next',c,d)
    show('rho',w/b,v/a);show('Y',l*a/(v*v),h*b/(w*w));show('next/r',c/b,d/a)
    print('PASS simple, strictly dominant, rho>5/4, Y<1')
if __name__=='__main__':run()