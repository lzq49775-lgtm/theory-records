"""Reconstruct the three multipliers and check every coefficient of the block bound."""
from fractions import Fraction as Q


def weights(k):
    # Solve for the pair, mixed and tree multipliers. Match the desired
    # A and X coefficients and keep unit weight on the common cost bound.
    system = [
        [Q(1), k, Q(0), Q(1,3)],
        [Q(0), Q(1,2), Q(0), Q(1,3)],
        [Q(1), Q(1), Q(1), Q(1)],
    ]
    for i in range(3):
        lead=system[i][i]
        assert lead
        system[i]=[v/lead for v in system[i]]
        for j in range(3):
            if i!=j:
                system[j]=[b-system[j][i]*a for a,b in zip(system[i],system[j])]
    return tuple(row[3] for row in system)


def residual(data,k,g,ratios,divisor):
    F,U,V,Qstar,D,R,L,E,A,X,Z,S,T,C=data
    # T denotes the entire block error 4G/H. All arguments may be signed
    # for testing a linear identity. Only feasible ledgers need nonnegative slacks.
    pair,mixed,tree=ratios
    gap=(Q(4,3)-g)*V+2*E+T-C
    baseline=U-F+(E+V-D-L-Qstar)
    reference=(A+X-(3*U-V-3*D+R-2*(E+L)))/3
    plans=(pair*(S-A)+mixed*(S-X/2-k*A+g*V)+tree*(S-Z/divisor))
    forest=(tree/divisor)*(Z-V/4+7*R+3*(E+L))
    cost=F+Qstar-S+T-C
    return gap-(baseline+reference+plans+forest+cost)


def coefficients(k,g,ratios,divisor):
    labels="F U V Qstar D R L E A X Z S T C".split()
    return {name:residual([Q(i==j) for i in range(len(labels))],k,g,ratios,divisor)
            for j,name in enumerate(labels)}


def check():
    k=Q(1,2**155)
    g=Q(1,2**165)
    w=weights(k)
    assert w==((1-2*k)/3,Q(2,3),2*k/3)
    assert min(w)>0 and sum(w)==1
    coeff=coefficients(k,g,w,20)
    assert set(name for name,val in coeff.items() if val)=={"V","R","L","E"}
    assert coeff["V"]==Q(103,15)*g
    assert coeff["R"]==Q(1,3)-7*k/30
    assert coeff["L"]==coeff["E"]==Q(1,3)-k/10
    assert min(coeff.values())==0
    print("recovered weights (1-2*k)/3, 2/3, 2*k/3")
    print("14 basis directions, 10 zero residuals, 4 positive residuals")
    print("surplus on V in units of gamma",coeff["V"]/g)
    # Sensitivity controls. These deliberately break this certificate.
    stale=coefficients(k,g,(Q(1,3),Q(2,3),Q(0)),20)
    assert stale["V"]<0 and stale["A"]!=0
    weaker=coefficients(k,g,w,200)
    assert weaker["V"]<0
    assert k/120-2*g/3==Q(118,15)*g
    print("negative controls detected: unadjusted old weights and 1/200 tree credit")
    H=2**172
    h=Q(1,H)
    rho=1+h
    xi=rho*h
    B=(Q(4,3)-g)*rho+2*xi+4*(1+rho+xi)*h
    exact=g*rho-Q(34,3)*h-10*h**2-4*h**3
    assert Q(4,3)-B==exact
    assert Q(18229,10000)<exact*2**166<Q(18230,10000)
    print("1.8229 < certified gain / 2^-166 < 1.8230")
    print("PASS")


if __name__=="__main__":
    check()
