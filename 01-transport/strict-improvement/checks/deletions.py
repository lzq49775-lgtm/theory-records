"""Two local counterexamples and an exact ledger of approximation errors."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod
from decimal import Decimal, localcontext


def five_cycle():
    # Rows i and i+1 (mod 5) occupy column i. All labels have x=1/2.
    edges=range(5)
    adj=lambda i: {(i-1)%5,(i+1)%5}
    incidence=[[int(i in (j,(j+1)%5)) for j in edges] for i in edges]
    det=sum((-1)**sum(p[i]>p[j] for i in edges for j in range(i+1,5))
            *prod(incidence[i][p[i]] for i in edges) for p in permutations(edges))
    assert abs(det)==2 and all(sum(row)==2 for row in incidence)
    # Per component at quota 5. Check knots and the final slope.
    for l in (0,2):
        rhs=5*l+5*max(2-l,0)-5
        coefficient=l-2+max(2-l,0)
        assert 5*max(0,coefficient)/Q(2)<=rhs
    assert 5*Q(1,2)<=5
    # Simultaneous peeling via private columns. Reinsert by greedy colors.
    layers=((0,2),(1,3),(4,))
    probs={}
    for layer in layers:
        for i in layer:
            assert not adj(i).intersection(layer)
            used={probs[j][0] for j in adj(i) if j in probs}
            color=next(k for k in range(3) if k not in used)
            assert color==layers.index(layer)
            probs[i]=(color,None)

    def distribution(bias):
        keys=list(bias)
        for bits in product([0,1],repeat=len(keys)):
            selected=set()
            mass=Q(1)
            for e,bit in zip(keys,bits):
                mass*=bias[e] if bit else 1-bias[e]
                if bit and selected.isdisjoint(adj(e)): selected.add(e)
            assert all(selected.isdisjoint(adj(i)) for i in selected)
            yield mass,selected
    def outputs(bias):
        states=list(distribution(bias))
        assert sum(m for m,s in states)==1 and all(m>=0 for m,s in states)
        return [sum(m for m,s in states if i in s) for i in edges]
    bias={}
    for layer in layers:
        for i in layer:
            avail=sum(m for m,s in distribution(bias) if s.isdisjoint(adj(i)))
            bias[i]=Q(1,4)/avail
            assert 0<bias[i]<1
    assert outputs(bias)==[Q(1,4)]*5
    # In each copy put coin i in input color i, so distinct colors are read.
    # For r+1 copies the first two coordinates alone carry statistic (2,5).
    # The complete move direction is (5,-2,0,...,0).
    step=min((1-bias[0])/5,bias[0]/2)
    first=bias.copy()
    second=bias.copy()
    first[0]+=5*step
    second[0]-=2*step
    assert (first[0],second[0])==(Q(7,8),0)
    assert 2*first[0]+5*second[0]==7*Q(1,4)
    # In each remaining input color, set the second copy's coin to zero.
    # These transfers preserve the statistic, which reads only coin 0.
    for i in (1,2,3,4):second[i]=0
    a,b=outputs(first),outputs(second)
    assert a[0]==Q(7,8)>Q(1,2) and b==[0]*5
    assert 2*a[0]+5*b[0]==Q(7,4)
    # Exactly r undecided variables per color. In the r undecided copies
    # delete all dependent outputs. The other copy gives the empty matching.
    r=2*2**344+1
    deleted=sum(a)+(r-1)*sum(outputs(bias))
    assert deleted<=5*r and 5*r<=r*5**3
    assert 10*(r+1)*2>3*5*(r+1)+r
    print("five-cycle determinant",det,"coin biases",*[bias[i] for i in edges])
    print("initial x=1/2, original y=1/4, final deleted marginal",a[0],
          "preserved statistic",2*a[0]+5*b[0])
    print("symbolic replication at r=2^345+1: final deleted mass <= 5r")


def light_zero():
    # One paid row with supply 1, eight unit columns, free supply 7.
    # Eight identical-price one-row pairs. The quota is one.
    x=[Q(1,8)]*8
    projected=[Q(1,2),Q(1,2)]+[0]*6
    a=Q(1,2**12)
    delta=a/1024
    assert max(x)<Q(1,4)
    for vector in (x,projected):
        assert sum(vector)==1 and max(vector)<=Q(1,2)
        for l in [0,1]:
            # A sentinel-deadline pair of supply 1.
            coeff=l-1+max(1-l,0)
            assert sum(vector)*max(0,coeff)<=l+8*max(1-l,0)-1
        assert sum((Q(1,2)+delta)*z for z in vector)==Q(1,2)+delta
    actual=sum(max(0,v-1) for v in projected)
    upper=3*delta*a/256
    assert actual==0<upper==Q(3,2**42)
    print("light example, no excess, repair 0, positive upper bound",upper)


def fmt(q):
    with localcontext() as ctx:
        ctx.prec=12
        return format(Decimal(q.numerator)/Decimal(q.denominator),".9E")


def ledger():
    H=2**172
    x=Q(1,H)
    rho=1+x
    xi=rho*x
    L=1+rho+xi
    eps=Q(1,2**166)
    gamma=2*eps
    kappa=Q(1,2**155)
    theta=Q(1,2**10)
    assert gamma==kappa*theta
    assert 2*kappa/100==Q(512,25)*gamma>15*gamma
    # Negative control for the old sufficient comparison. Change only theta
    # in the scalar implication, not in the algorithm or in the global ledger.
    wrong=kappa/512
    Y=Q(1,100)
    A=(Y-2*wrong)/(3-2*kappa)
    X=Y-A
    assert 9*wrong<2*kappa/100<(15-6*kappa)*wrong
    assert 0<A<=X and A==X/2+kappa*A-wrong
    assert A<Y/3+wrong
    credit=(Y-2*gamma)/(3-2*kappa)
    assert credit>Y/3+gamma
    print("first case: 2*kappa/(100*gamma) = 512/25 > 15")
    print("negative control: theta=1/512 passes 9 but loses the scalar implication")
    assert Q(1,300)>2*gamma
    assert Q(9,1000)-Q(1,300)>gamma
    # These are inside the local comparison. Do not subtract them twice.
    a=theta/4
    beta0=Q(1,2**77)
    for beta,regular in product([Q(1),beta0],[False,True]):
        lam=Q(2**42)/beta
        C=lam if regular else Q(1)/beta
        tau=a/(128*C)
        delta=tau/8
        repair=0 if regular else 3/lam
        small=20*delta*tau*C
        assert repair<=3*delta*a/256 and small==20*delta*a/128
        assert 6*delta*tau<=4
        after=delta*a-repair-small
        assert after>=delta*a/2>=beta/2**77
        substitution=beta0/2 if beta==1 else 0
        assert after-substitution>=kappa
        print("local", "regular" if regular else "light", "beta",beta,
              "repair/gross",repair/(delta*a),"small/gross",small/(delta*a),
              "net/gross",after/(delta*a))
    # Every global term below is in units eps * OPT.
    tier=(Q(4,3)-gamma)*(rho-1)/eps
    history=2*xi/eps
    block=L*x/eps
    grid=L*x*x/eps
    lp=2*grid
    nterm=Q(120,4096)*block
    # J >= d >= 2^184. No need to instantiate the constants.
    j3_floor=2**552
    early=Q(42,1000*(j3_floor+10))*block
    extras=Q(4,1000*(j3_floor+10))*block
    late=Q(6,1000)*block
    # Joint charge of the three r-terms is <= 6/1000 by 46 <= 60.
    assert 42+4<=6*10
    assert grid+lp+nterm+early+extras+late<block
    assert Q(120,4096)+Q(6,1000)+3*x<1
    aggregate=tier+history+4*block
    exact=(Q(4,3)-gamma)*rho+2*xi+4*L*x
    assert Q(4,3)-exact==(2-aggregate)*eps
    assert Q(18229,10000)<2-aggregate<Q(18230,10000)
    assert aggregate<1
    for name,z in [
        ("tier uplift",tier),("history",history),
        ("large grid",grid),("large packing",lp),
        ("large n_B/d",nterm),("large early 42r",early),
        ("large extra 4r",extras),("large final 6rJ^3",late),
        ("fallback Q*>G",block),("paper pooled 4G/H",4*block),
        ("all paper errors",aggregate),("gain left",2-aggregate),
        ("slack beyond theorem",1-aggregate),
        ("gain with pooled G/H",2-tier-history-block)]:
        print(name,fmt(z))
    print("exact rational comparisons passed; decimals for display only")


if __name__=="__main__":
    five_cycle()
    light_zero()
    ledger()
    print("PASS")
