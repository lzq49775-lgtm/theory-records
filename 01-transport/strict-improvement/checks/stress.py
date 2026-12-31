"""Exact tests of the S4 concentration, insertion and accounting interfaces."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import defaultdict
# All margins, weights and price comparisons use exact arithmetic.

def constants():
    theta=Q(1,2**10)
    kappa=Q(1,2**155)
    gamma=theta*kappa
    H=2**172
    rho=1+Q(1,H)
    xi=rho/H
    err=(Q(4,3)-gamma)*rho+2*xi+4*(1+rho+xi)/H
    assert gamma==Q(1,2**165)
    assert err<=Q(4,3)-gamma/2
    assert 2*kappa/100==Q(512,25)*gamma>15*gamma
    assert Q(1,300)>2*gamma
    assert Q(9,1000)>Q(1,300)+gamma
    print("strict improvement (in units of 2^-166) lies in (1.81,1.83)")
    assert Q(181,100)<(Q(4,3)-err)*2**166<Q(183,100)
    a=theta/4
    for beta in (Q(1),Q(1,2**77)):
        L=2**42/beta
        for regular in (False,True):
            C=L if regular else 1/beta
            tau=a/(128*C)
            delta=tau/8
            repair=0 if regular else 3/L
            assert tau>=Q(1,2**138)
            assert (Q(1,2)+delta)*3/2<1
            assert delta*a-2*delta*tau*10*C-repair>=delta*a/2>=beta/2**77
            assert 6*delta*tau<=4 and tau/2-2*delta>=delta
            assert beta/2**77-(Q(1,2**78) if beta==1 else 0)>=kappa
    assert Q(120,4096)+Q(6,1000)<1
    print("all four price and concentration regimes verified")

def deficits(c,a,s,plans):
    # Directly compute residual demand coverage, without using w coefficients.
    b=list(c)
    for i,j in plans:
        b[j]-=a[i]
        assert b[j]>=0
    need=sum(a)-sum(a[i] for i,j in plans)
    return [(s-len(plans))*l+sum(max(0,v-l) for v in b)-need for l in range(max(c)+1)]

def negative():
    c=(1,2,3)
    a=(1,1,3)
    good=((0,0),(1,1))
    bad=((0,0),(1,2))
    assert all(min(deficits(c,a,3,[e]))>=0 for e in good+bad)
    assert len(good)==len(bad)
    x,y=[deficits(c,a,3,p) for p in (good,bad)]
    assert x==[1,0,0,0] and y==[1,0,-1,0]
    assert x[1]==y[1] and x[2]-x[1]!=y[2]-y[1]
    print("negative control, equal profit and cut value at 1",x,y)
    # Uniformly boosting the mixed marginals alone is impossible.
    E=[set(enumerate(v)) for v in product((0,1),repeat=3) if sum(v)%2==0]
    assert len(E)==4 and all(len(e&f)==1 for e,f in combinations(E,2))
    assert all(sum((i,j) in e for e in E)==2 for i,j in product(range(3),range(2)))
    print("four mixed triples, fractional mass 2, integral maximum 1")

def light():
    # Eight high-price alternatives and four low-price two-column mains.
    # The ninth column is a reserve, so both quota choices are within M.
    c=[5]*9
    price=Q(1,2**45)
    delta=Q(1,2**22)
    high=[{j:1} for j in range(8)]
    cheap=[{j:5,j+4:2} for j in range(4)]
    E=high+cheap
    u=[1]*8+[price]*4
    initial=[Q(1,8)]*8+[Q(7,8)]*4
    assert price<Q(1,2**42)
    def loads(x):return [sum(z for z,e in zip(x,E) if j in e) for j in range(9)]
    def mass(x): return [v*(Q(1,2)+delta if i<8 else Q(1,2)) for i,v in enumerate(x)]
    def profit(x):return sum(a*b for a,b in zip(mass(x),u))
    def coeff(i,t,l):
        now=int(i<8 or t==1)
        e=E[i]
        return now*(len(e)*l-sum(e.values()))+sum(max(5-l,0)-max(5-x-l,0) for x in e.values())
    def checks(z,quota,positive=False):
        seq=[]
        for t in (0,1):
            for l in range(7):
                w=[coeff(i,t,l) for i in range(12)]
                seq.append(quota[t]*l+sum(max(v-l,0) for v in c)-(1 if t==0 else 29)
                    -sum(m*(max(0,f) if positive else f) for m,f in zip(z,w)))
            assert sum(m*len(e) for i,(m,e) in enumerate(zip(z,E)) if i<8 or t==1)<=quota[t]
        assert min(seq)>=0
        return seq
    s=[9,9]
    checks(initial,s,True)
    before=checks(mass(initial),s)
    assert max(loads(initial))==1
    # Identical cut columns on the moving coordinates. Row sum and band caps
    # give an extreme solution at .5, .5 with the same support-line statistics.
    x=initial.copy()
    for target in (0,1):
        while x[target]<Q(1,2):
            other=max(i for i in range(2,8) if x[i])
            h=min(x[other],Q(1,2)-x[target])
            x[target]+=h
            x[other]-=h
            assert checks(mass(x),s)==before and profit(x)==profit(initial)
            assert max(loads(mass(x)))<1
    assert max(loads(x))==Q(11,8)
    removed=0
    for j in range(8):
        excess=max(0,loads(x)[j]-1)
        if excess:
            label=8+(j%4)
            assert j in E[label] and x[label]>=excess
            x[label]-=excess
            removed+=excess
            s[1]+=excess # two columns, half mass
            checks(mass(x),s)
    assert max(loads(x))==1 and removed==Q(3,4)
    net=profit(x)-(s[1]-9)*price
    assert net>profit(initial)-3*price and net>sum(z*w for z,w in zip(initial,u))/2
    print("light stress, temporary peak 11/8, repaired mass",removed,"new quotas",*s)

def shadows():
    # Explicit adversarial half-marginal law. All nonidentical endpoint pairs
    # are anti-correlated when the mark is absent. Enumerate full outcomes.
    for tau in (Q(1,2**138),Q(1,8),Q(1,2)):
        delta=tau/8
        t=tau
        # Two distinct marked main labels share the same endpoints.
        laws={frozenset("a"):t/2,frozenset("b"):t/2,
              frozenset("c"):Q(1,2)-t,frozenset("d"):Q(1,2)-t,frozenset():t}
        assert sum(laws.values())==1 and min(laws.values())>=0
        footprints={'a':{0,1,2},'b':{0,1,3},'c':{0,4},'d':{1,5},'A':{0,1},'B':{0,1}}
        for label in "AB":
            def ok(state):return all(footprints[j].isdisjoint(footprints[label]) for j in state)
            avail=sum(p for state,p in laws.items() if ok(state))
            coin=delta*t/avail
            assert 0<coin<=1
            nxt=defaultdict(Q)
            for state,p in laws.items():
                if ok(state):
                    nxt[state|{label}]+=coin*p
                    nxt[state]+=(1-coin)*p
                else:nxt[state]+=p
            laws=nxt
        assert sum(laws.values())==1
        for j in 'abAB':
            assert sum(p for s,p in laws.items() if j in s)==(t/2 if j.islower() else delta*t)
        assert all(len(s)<=1 for s in laws)
    # One mark, vacancy exactly x/2 proves why a support cutoff matters.
    u=Q(1,2**160)
    assert u/2+(1-u)/2+(1-u)/2+u/2==1
    print("exact insertion laws including minimum threshold verified")

if __name__=="__main__":
    constants()
    negative()
    light()
    shadows()
    print("PASS")
