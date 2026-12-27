"""Separate three-band check directly in the original temperature variables."""
import json
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
from bridge import BASE, EDGES, ACTIVE, weights, need, direct


def law(m,q):
    return {'A':[1,1,1], 'B':[1,64,q], 'C':[1,64,64]}[m]


def K(m,t,q):
    return sum(a*min(1,max(t-j,0)) for j,a in enumerate(law(m,q)))


def solve3(M):
    for i in range(3):
        pivot=M[i][i]
        need(pivot>0,"positive pivots")
        M[i]=[Q(x,pivot) for x in M[i]]
        for j in range(3):
            if j!=i:
                M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
    return [row[3] for row in M]


def current(w,q,reverse):
    ends=(3,0) if reverse else (0,3)
    for cell in product(range(3),repeat=3):
        M=[[Q(0)]*4 for _ in range(3)]
        for (i,j,m),a in zip(EDGES,w):
            for h,n in [(i,j),(j,i)]:
                if h in [0,4]:
                    continue
                row=M[h-1]
                for l,r in [(h,a),(n,-a)]:
                    if l in [0,4]:
                        row[3]-=r*K(m,ends[l//4],q)
                    else:
                        s=cell[l-1]
                        k=law(m,q)[s]
                        row[l-1]+=r*k
                        row[3]-=r*(K(m,s,q)-s*k)
        temps=solve3(M)
        if not all(j<=t<=j+1 for t,j in zip(temps,cell)):
            continue
        temps=[ends[0]]+temps+[ends[1]]
        net=[0]*5
        for (i,j,m),a in zip(EDGES,w):
            flux=a*(K(m,temps[i],q)-K(m,temps[j],q))
            net[i]+=flux
            net[j]-=flux
        need(net[1:4]==[0,0,0] and net[-1]==-net[0],"heat balance")
        return abs(net[0])
    raise ArithmeticError("no feasible cell")


def R(w,p):
    q=Q(p,100)
    return current(w,q,False)/current(w,q,True)


def verify():
    d=json.loads(Path(__file__).with_name('equal_bridge.json').read_bytes())
    u=[Q(x,d['temp_scale']) for x,y in d['nodes']]
    w=[]
    for e,(i,j,m,a,b) in zip(EDGES,d['edges']):
        need(e==(i,j,m),"archived graph")
        w.append(Q(a,d['totals'][1])/(K(m,u[j],1)-K(m,u[i],1)))
    need(R(w,100)==Q(8046202,4108597),"old baseline")
    for p in [99,100,101]:
        old=R(w,p)
        score=Q(12900 if p<=100 else 12800+p,6500+p)
        revised=R(BASE,p)
        worst_corner=R(weights(ACTIVE),p)
        need(revised==direct(BASE,p) and worst_corner==direct(weights(ACTIVE),p),"independent state solve")
        print(f'q={p}/100 old={float(old):.12f} new={float(revised):.12f} '
              f'specified corner={float(worst_corner):.12f} S={float(score):.12f}')
        if p==101:
            need(old<score<worst_corner,"reference separation")
    print("PASS: original three-band laws, rational elimination, no preassigned cells.")


if __name__=='__main__':
    verify()

