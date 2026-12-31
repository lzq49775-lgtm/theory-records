"""Three independent copies of a five-output law, tested by outcome transfer."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from math import prod

def run(d):
    t=d
    p=(1-t)/2
    a=d*t/(1-t/2)
    h=p*(2*a-a*a)
    m=p-h
    assert Q(1,3)<m<Q(1,2) and 0<t<4*d
    # Star, pair mains (conditionally independent when the star is absent),
    # then projected pairs (each sees only its own row as a possible blocker).
    biases=[p,t/(2*(1-p)),t/(2*(1-p)),a,a]
    law=defaultdict(Q)
    double=Q(0)
    for bits in product((0,1),repeat=5):
        pr=prod(x if k else 1-x for k,x in zip(bits,biases))
        f=bits[0]
        r,s=[(1-f)*v for v in bits[1:3]]
        u,v=bits[3]*(1-r),bits[4]*(1-s)
        double+=pr*f*u*v
        out=(f*(1-u)*(1-v),r,s,u,v)
        assert out[0]+r+u<=1 and out[0]+s+v<=1
        law[out]+=pr
    assert double==p*a*a>0 and h+double==2*p*a
    assert h!=p*(2*d*t-(d*t)**2)
    def marg(D):
        assert min(D.values())>=0 and sum(D.values())==1
        return [sum(q*k[i] for k,q in D.items()) for i in range(5)]
    only=(1,0,0,0,0)
    y=marg(law)
    assert law[only]==m and y==[m,t/2,t/2,d*t,d*t]
    # Transfer to the first variable, compensating equally on the other two.
    fixed={only:Q(1)}
    left={k:((3*x-1)/2 if k==only else 3*x/2) for k,x in law.items()}
    I=marg(fixed)
    eta=[2*v for v in marg(left)]
    assert eta[0]==3*m-1 and sum(eta)<=10
    assert all(3*b==i+e for b,i,e in zip(y,I,eta))
    # Both components are discarded. A single loss vector prices every tier.
    quotas=[2,4,5+h]
    D=[2,1,1,1,1]
    counts=[[0,1,1,1,1],[2,1,1,1,1],[1,1,1,1,1]]
    gain=[6,4,4,4,4]
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    stale=[2*v for v in y]
    quotas3=[]
    for j,need in enumerate([2,4,5]):
        Z=[2*int(j==0),0,0,0,0]
        H=[k-w for k,w in zip(counts[j],D)]
        assert 3*dot(y,Z)-dot(I,Z)==dot(eta,Z)
        if j==0:assert dot(stale,Z)!=dot(eta,Z)
        assert 5-need-dot(y,Z)>=0 and quotas[j]>=dot(y,counts[j])
        q=3*quotas[j]+30-3*dot(y,H)-dot(I,D)
        quotas3.append(q)
        assert q>=15-dot(I,D)
        assert 15-dot(I,D)-(3*need-2*int(j>=1))==3*(5-need-dot(y,Z))+dot(eta,Z)
    assert 3*dot(y,gain)-dot(I,gain)==dot(eta,gain)!=dot(stale,gain)
    assert 3*dot(quotas,[2,1,1])+120-3*dot(y,[1,4,4,4,4])+dot(eta,gain)==dot(quotas3,[2,1,1])+2
    assert h*2==h*1+(quotas[2]-5)
    print("delta",d,"cancel",h,"double",double,"final lost star",eta[0])
if __name__=="__main__":
    for d in (Q(1,2**17),Q(1,2**10)):run(d)
    print("PASS frozen hits, categorical transfer, two stale statistics rejected")
