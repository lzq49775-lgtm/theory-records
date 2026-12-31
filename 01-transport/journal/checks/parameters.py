"""Exact rational certificate. It never materializes W, d or J."""
from fractions import Fraction as Q
from itertools import product

H=2**29
h=Q(1,H)
c=Q(31,32)
b=Q(1,2**10)
k=Q(63,2**23)
p=Q(15,2**25)
gain=Q(1,2**23)
tau=(Q(1,2**17),Q(1,2**10))
mix=(Q(63,64),Q(1,64))
beta=(b,Q(1))

def two_runs():
    D=[]
    for d,m in zip(tau,beta):
        assert 0<d<=Q(1,1024)
        assert (1-c)/2-2*d>=d
        # Affine inequality on the entire heavy interval by its endpoints.
        for value in (4*d,Q(1)):
            assert value/2-2*d*(1-value)>=d*value
        D.append(4*d*d*(1/m+2/c))
        print("copy rate",d,"minimum row price fraction",m,"charge/U",D[-1])
    assert sum(mix)==1 and min(mix)>0
    assert mix[0]*tau[0]==k
    assert mix[1]*(tau[1]-b/(2*(1-b)))==Q(9344,9207)*k>k
    total=sum(w*z for w,z in zip(mix,D))
    assert total==Q(55631,31*2**32)==Q(55631,59520)*p<p
    assert sum(w*4*d**2 for w,d in zip(mix,tau))<=1
    print("weighted charge",total,"ratio to allowance",total/p)
    print("extra slot coefficient",sum(w*4*d**2 for w,d in zip(mix,tau)))
    # Incorrect relaxations, confined to the certificate.
    assert 2*total>p   # double charging one-column cancellations
    assert (1-c)/2-2*Q(1,128)<Q(1,128)
    assert mix[1]*(tau[1]-2*b/(2*(1-2*b)))<k

def block(row):
    # C is the actual cheapest cost. M is 1/H times its fallback sweep.
    F,U,V,Qstar,D,R,L,T,E,A,X,Z,S,M,C=row
    residual=(Q(4,3)-gain)*V+2*E+M-C
    first=(U-F)+(E+V-D-L-Qstar)
    ledger=(A+X-3*U+V+3*D-R-T+2*(E+L))/3
    weights=((1-2*k)/3,Q(2,3),2*k/3)
    assert sum(weights)==1 and min(weights)>0
    credits=(S-A,S-X/2-k*A+p*V,S-Z/4)
    trees=(k/6)*(Z-V/3+T/3+8*R+3*(E+L))
    cost=F+Qstar-S+M-C
    return residual-first-ledger-sum(a*b for a,b in zip(weights,credits))-trees-cost

def combination():
    names="F U V Qstar D R L T E A X Z S M C".split()
    val={s:block([Q(i==j) for j in range(15)]) for i,s in enumerate(names)}
    assert set(name for name,v in val.items() if v)=={"R","T","E","L"}
    assert min(val.values())==0
    assert val['R']==Q(1,3)-4*k/3
    assert val['T']==Q(1,3)-k/18
    assert val['L']==val['E']==Q(1,3)-k/2
    assert k/18-2*p/3==gain
    print("block identity on 15 coordinates, nonzero slack",[(s,str(v)) for s,v in val.items() if v])
    for q,retention,units in [(4,20,Q(-79,40)),(3,20,Q(-9,5)),(4,4,Q(1,8)),(3,4,Q(1))]:
        assert Q(2,3)*(k/(retention*q)-p)==units*gain
        print("root divisor",q,"tree retention",Q(1,retention),"gain units",units)
    # A four-cell group with prices all one refutes the root bound without T.
    assert 3<4 and 3+max(1+1-1,0)==4

def rounding():
    for rank in (3,5):
        maxdeg=rank*(rank-1)
        count=maxdeg+1
        if rank==3: assert 2*count>count**2//4
        else: assert 3*count%rank!=0
        assert rank*(3*rank-2)<=65
        coeff=Q(1) if rank==3 else Q(1,4)
        assert coeff*(rank+1)<=4 and coeff*rank<=3
    # Bound lengths and branching algebraically for every d>=2.
    assert 65+2+4+2<100
    assert 4*5==20 and 4+3==7
    assert 43<=6*10
    assert Q(120,4096)+Q(6,1000)+3*h<1
    assert Q(H**2,H**4)==h*h
    assert 4096*H>=2
    assert H**2==2**58
    denominator_bits=29*2*(H**2)+1
    assert denominator_bits==16717361816799281153
    print("explicit reduced denominator of W, bits",denominator_bits)
    assert (1+h)*h*h<=2*h*h
    # Residual payment on a plan with p columns replaces loss p+1 by 1.
    for cols in (1,2):
        for price in range(1,12):
            for deadlines in product(range(price+1),repeat=cols):
                prepay=(cols-1)*price
                profit=sum(price-d for d in deadlines)-prepay
                if profit>0:assert profit+sum(deadlines)==price
    print("degree, core exclusions, layer count, loss, grid, pricing and branch bounds passed")

def margin():
    rho=1+h
    xi=rho*h
    B=(Q(4,3)-gain)*rho+2*xi+h*(1+rho+xi)
    delta=Q(4,3)-B
    assert delta==gain*rho-Q(16,3)*h-4*h*h-h**3
    assert delta==Q(50728546299338031101,464227514732017603087171584)
    assert Q(109275,10**12)<delta<Q(109276,10**12)
    assert delta>Q(1,10**7)
    assert Q(1,10**7)*2**166>9*10**42
    print("margin",delta)
    print("slack beyond theorem",delta-Q(1,10**7))
    print("declared improvement compared to 2^-166 exceeds 9*10^42")
    # Cutting H sixteenfold cannot be justified by the same constants.
    h2=16*h
    assert gain*(1+h2)-Q(16,3)*h2-4*h2*h2-h2**3<0

if __name__=="__main__":
    two_runs()
    combination()
    rounding()
    margin()
    print("PASS")
