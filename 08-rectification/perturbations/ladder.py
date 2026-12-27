"""Certify both changes of ordering for the archived ladder, using only stdlib.

Decimal arithmetic proposes voltages. The acceptance test is exact and uses
the full rational conductances. No accuracy assumption on Decimal is needed.
"""
import csv
import json
import hashlib
from math import lcm
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from pathlib import Path

REF = "bfaa8eb59da9db7971d6f5b988f2f25280a2800fcfdf2a33e29c6fcd2b7654fa"


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def ladder():
    # Reconstruct the exact data of DiodeBounds/data/equal_ladder.json from
    # the two design coordinates per node. See original paper section 19.
    with Path(__file__).with_name('equal_design.csv').open(encoding='utf8',newline='') as f:
        reader=csv.reader(f)
        next(reader)
        nodes=[(Q(0),Q(3))]
        for j,i,X,s in (map(int,row) for row in reader):
            need(len(nodes)==1+25*j+i and 0<=i<25, 'node order')
            U=Q(X,100000)
            nodes.append((min(U,1)+max(0,U-1)*Q(1,64),3-Q(s,100000)))
    need(len(nodes)==426,'node count')
    u,v=nodes[401]
    nodes.extend([(u+(3-u)*(v-1)/(v-Q(63,64)),Q(1)),(Q(3),Q(0))])
    def K(m,t):
        return t if m=='A' else t+63*max(0,(min(t,2) if m=='B' else t)-1)
    def rate(i,j,m):
        return (K(m,nodes[j][0])-K(m,nodes[i][0]))/(K(m,nodes[i][1])-K(m,nodes[j][1]))
    edges=[]
    net=[[Q(0),Q(0)] for _ in nodes]
    def add(i,j,m,r):
        a=rate(i,j,m)
        need(r>0 and a>0,'nonpositive current')
        edges.append([i,j,m,r*a,r])
        for s,c in enumerate([r*a,r]):
            net[i][s]+=c
            net[j][s]-=c
    add(401,426,'A',Q(1))
    add(426,427,'C',Q(1))
    # At each unsolved node there are two unknowns (one entering B
    # current and one leaving C current), and two balance equations.
    for row in reversed(range(17)):
        for col in range(25):
            j=25*row+col+1
            i=j-25 if row and col!=24 else 0
            k=j+1 if col!=24 else 427
            b,c=rate(i,j,'B'),rate(j,k,'C')
            f,r=net[j]
            y=(f-r*c)/(b-c)
            add(i,j,'B',y)
            add(j,k,'C',y-r)
    edges=edges[2:]+edges[:2]
    edges=[e for row in reversed(range(17)) for e in edges[50*row:50*(row+1)]]+edges[-2:]
    need(all(a==b==0 for a,b in net[1:-1]), 'internal heat balance')
    need(all(a+b==0 for a,b in zip(net[0],net[-1])), 'terminal heat balance')
    T=lcm(*(v.denominator for pair in nodes for v in pair))
    R=lcm(*(v.denominator for e in edges for v in e[3:]))
    doc=dict(bands=[0,1,2,3],temp_scale=T,nodes=[[int(x*T),int(y*T)] for x,y in nodes],
             edges=[[i,j,m,int(f*R),int(r*R)] for i,j,m,f,r in edges],
             totals=[int(z*R) for z in net[0]])
    raw=json.dumps(doc,sort_keys=True,separators=(',',':')).encode('ascii')
    need(hashlib.sha256(raw).hexdigest()==REF,'different archived ladder')
    F,I=net[0]
    need(F>I>0 and len(edges)==852, 'ladder size and orientation')
    # Active affine ranges and discrete comparison test.
    u,v=map(list,zip(*nodes))
    need(min(v[:426])>=2 and v[426]==1 and v[-1]==0, 'temperature profile')
    v[-1]=Q(63,64)
    g=[]
    div=[Q(0)]*428
    alpha=Q(0)
    for i,j,m,f,r in edges:
        if m=='B':
            need(j<426 and max(u[i],u[j])<=2,'B endpoint')
            div[i]+=r
            div[j]-=r
            alpha+=r*(v[i]-v[j])
        elif m=='A':
            need(j<427,'A endpoint')
        w=f/(K(m,u[j])-K(m,u[i]))/I
        c=w*(64 if m=='C' else 1)
        need(c>0 and c*(v[i]-v[j])==r/I, 'virtual cold terminal or weight')
        g.append((i,j,m,c))
    need(max(div[1:-1])<=0 and sum(x<0 for x in div[1:-1])==425,'B divergence')
    alpha/=I*Q(129,64)
    F/=I
    need(Q(47,100)<alpha<Q(1,2) and Q(196,100)<F<2, 'energy split and forward current')
    need(1/(1-alpha*Q(3,103))>Q(1013,1000), 'Thomson bound for q=1.03')
    print(f"428 nodes, 852 rods. Canonical original SHA-256: {REF}")
    print(f"Nonpositive interior B divergence: 425 strict, 1 equality. F={float(F):.14f}, alpha={float(alpha):.14f}")
    return F,g


def trial(g,q,scale):
    # A banded Dirichlet solve with endpoints V_0=129/64 and V_427=0.
    n=426
    with localcontext() as context:
        context.prec=56
        A=[[D(0)]*(n+1) for _ in range(n)]
        for i,j,m,c in g:
            a=c*(q if m=='B' else 1)
            b=D(a.numerator)/D(a.denominator)
            for row,col in ((i,j),(j,i)):
                if 0<row<=n:
                    A[row-1][row-1]+=b
                    if col==0:
                        A[row-1][-1]+=b*129/64
                    elif col<=n:
                        need(abs(row-col)<=25,'bandwidth')
                        A[row-1][col-1]-=b
        for i in range(n):
            hi=min(i+26,n)
            for j in range(i+1,hi):
                if not A[j][i]:
                    continue
                t=A[j][i]/A[i][i]
                for h in range(i+1,hi):
                    A[j][h]-=t*A[i][h]
                A[j][-1]-=t*A[i][-1]
        V=[D(0)]*n
        for i in reversed(range(n)):
            V[i]=(A[i][-1]-sum(A[i][j]*V[j] for j in range(i+1,min(i+26,n))))/A[i][i]
        return [scale*129//64]+[int(v*scale) for v in V]+[0]


def bound(g,q):
    scale=10**38
    V=trial(g,q,scale)
    need(V[0]*64==129*scale and V[-1]==0, 'trial endpoints')
    # Exact signed edge currents rounded down with an explicit error allowance.
    b=[0]*428
    for i,j,m,c in g:
        a=c*(q if m=='B' else 1)
        f=a.numerator*(V[i]-V[j])//a.denominator
        b[i]+=f
        b[j]-=f
    margin=sum(abs(b[i]) for i in range(1,427))+2*len(g)
    need(margin<10**10,'insufficient trial accuracy')
    return Q(b[0]-margin,scale),Q(b[0]+margin,scale)


def verify():
    F,g=ladder()
    for name,lo,hi in [('original two rods','0.7027907898','0.7027907899'),
                       ('all series-parallel','0.6911244145','0.6911244146')]:
        for side,t in enumerate([lo,hi]):
            q=1+Q(t)/100
            threshold=F*(65+q)/(129 if name=='original two rods' else 128+q)
            lower,upper=bound(g,q)
            gap=lower-threshold if side else threshold-upper
            need(gap>0 and 0<lower<=upper<F,'strict ordering')
            print(f'{name:20} {t}% : ladder {"loses" if side else "wins "}, '
                  f'signed margin {float(gap):.5g}, current enclosure width {float(upper-lower):.4g}')
    print("PASS: two bracketing intervals. See proof for the global monotonicity argument.")


if __name__=='__main__':
    verify()

