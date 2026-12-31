"""Small exact block examples and symbolic sensitivity. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import ceil

def sweep(a,c,fee):
    rows=[]
    order=sorted(range(len(c)),key=lambda j:-c[j])
    left=list(c)
    for v in a:
        out=[0]*len(left)
        for j in order:
            out[j]=min(v,left[j])
            left[j]-=out[j]
            v-=out[j]
        assert v==0
        rows.append(out)
    cost=sum(f*sum(v>0 for v in row) for f,row in zip(fee,rows,strict=True))
    return left,rows,cost

def history():
    for m in (Q(1),Q(1,37),Q(2**120+1,11)):
        for v in (Q(1),Q(9,11),Q(1,10**80+7)):
            b=[5*m,4*m,3*m]
            origin=tuple(b)
            c,first,w=sweep([5*m],b,[10*v])
            assert c==[0,4*m,3*m] and tuple(b)==origin
            z,second,G=sweep([3*m],c,[v])
            assert z==[0,m,3*m] and c==[0,4*m,3*m] and G==v
            after,final,zero=sweep([4*m],z,[0])
            assert after==[0]*3 and zero==0
            assert list(map(sum,zip(*(first+second+final))))==b and w+G==11*v
            # Reference uses columns 0,2,1. Only one of its first two columns is live.
            V=E=L=v
            assert sum(c[j]>0 for j in (0,2))*v==V+E-L==v
            assert sweep([5*m,3*m,4*m],b,[0]*3)[2]==0
    # Two previously created partial columns may both remain partial.
    c,_,_=sweep([1],[5,5,5],[2000])
    c,_,_=sweep([1],c,[200])
    assert c==[4,4,5]
    # One disjoint offer sends 1 to the previously full column. The other
    # row can send 3 to column 0, leaving all three partial.
    z=[c[0]-3,c[1],c[2]-1]
    assert sum(0<x<5 for x in z)==3
    assert sum(0<x<y for x,y in zip(z,c))==2
    assert sum(x<y==5 for x,y in zip(z,c))==1
    print("PASS exact and free rows, scaled histories, inherited versus new partial columns")

def shift():
    cases=0
    for H in (2,3,4):
        K=H**2
        rho=1+Q(1,H)
        for gaps in product((2,K-1,K,K+2),repeat=3):
            q=[Q(1)]
            for g in gaps:q.append(q[-1]/rho**g)
            # If a repeated test value occurs it remains the same gap.
            gap=[max(a for a in range(1,K+1) if rho**a*y<=x)
                 for x,y in zip(q,q[1:])]
            pos=[0]
            for g in gap:pos.append(pos[-1]+g)
            cut=[0]*len(gap)
            for s in range(K):
                bins=[(a-s)//K for a in pos]
                for j in range(len(gap)):
                    cut[j]+=bins[j]!=bins[j+1]
                for k in set(bins):
                    group=[x for j,x in enumerate(q) if bins[j]==k]
                    assert len(group)<=K and max(group)*rho<=rho**(2*K)*min(group)
            assert cut==gap
            for j in range(4):
                assert sum(g*x for g,x in zip(cut[j:],q[j+1:]))/K<=q[j]/H
            cases+=1
    print("PASS shifted blocks",cases,"including capped gaps and negative starting bins")

def constants():
    h=Q(1,2**29)
    k=Q(63,2**23)
    loss=Q(15,2**25)
    def margin(b):
        gain=Q(2,3)*(k*b/3-loss)
        return Q(4,3)-((Q(4,3)-gain)*(1+h)+2*h*(1+h)+h*(2+2*h+h*h))
    v=margin(Q(5,21))
    assert 0<v<Q(1,10**7)<margin(Q(1,4)) and Q(893,10**10)<v<Q(895,10**10)
    print("PASS sensitivity at 5/21",v)
    # Capped quota floor, including a zero guess that must be skipped.
    H=2**29
    for M in (1,7,103):
        for count in range(1,M+1):
            for scale in (Q(2,7),Q(10**95+1,2**191),Q(31,2)):
                for ratio in (Q(1),Q(9,7),Q(2**260)):
                    G=scale*count*ratio
                    j=ceil(H**4*scale*count/G)
                    quota=min(M,j*G//(H**4*scale))
                    assert 1<=j<=H**4 and count<=quota<=M
                    assert 0<=scale*(quota-count)<=G/H**4
    assert 1//H**4==0
    print("PASS quota endpoints and capped floor")
if __name__=="__main__":
    history()
    shift()
    constants()
