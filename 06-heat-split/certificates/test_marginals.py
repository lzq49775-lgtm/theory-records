"""Reproducible regression and exact-device tests. No scientific dependencies."""
from safe_marginals import (Reading,scores,scaled,sign,difference,log_bounds,slope_bounds,
                            compatible,calibrate,display,Q,_same_power)
from itertools import permutations,product

if not __debug__:raise RuntimeError("Use Python without -O")
def contains(B,x):return B[0]<=x<=B[1]
def encloses(B,C):return contains(B,C[0]) and contains(B,C[1])
def overlap(B,C):return max(B[0],C[0])<=min(B[1],C[1])

def check_points():
    count=0
    for h in [1,2,4]:
        for k in [1,2]:
            refK=scaled(k,log_bounds(2,85))
            # v=1/h, K=k log 2. Then exp(K(s-h)) = 2^(k(s-h)).
            def generate(s):
                q=Q(2)**(k*(s-h))
                F=1/(h+(s-h)*q/(q-1))
                return Q(1,s),s*F,scaled((s*F)**2,slope_bounds(q,85))
            for a,b in permutations([i for i in [1,2,3,4,5] if i!=h],2):
                w,r,d1=generate(a)
                u,z,d2=generate(b)
                assert compatible(w,r,u,z)
                test=calibrate(w,r,u,z,bits=48)
                assert contains(test.hot_capacity,Q(1,h)),(test.hot_capacity,h)
                assert encloses(test.conductance,refK)
                assert encloses(test.first_Fprime,d1)
                assert encloses(test.second_Fprime,d2)
                assert test.tau[1]-test.tau[0]<=Q(1,2**48)
                count+=1
    print("Exact two-rate devices in both orders",count)
    for args in [(1,'.5',2,'.25'),(1,'.5',2,'.30'),(2,'.5',1,'.75'),(1,'.75',2,'.5')]:
        assert not compatible(*args)
        try:calibrate(*args)
        except ValueError:pass
        else:raise AssertionError(args)
    for i,j,p,q in product(range(1,6),repeat=4):
        a,b=Q(i,5),Q(j,5)
        assert _same_power(a,b,Q(p,q))==(a**p==b**q)
    print("Exact compatibility endpoint tests and 625 rational power comparisons PASS")
    out=calibrate(1,'.5',2,'.27')
    print("Example (1,.5),(2,.27): v",display(out.hot_capacity),"K",display(out.conductance))
    print("F' at the two rates",display(out.first_Fprime),display(out.second_Fprime))

def check_main():
    for top,singles,n,P,C in [([(16,8),(20,14),(24,19)],(100,50),3,25,23),
                               ([(16,t) for t in [8,12,14,15]],(124,62),4,31,24)]:
        A=scores([Reading(h,u,1,h-(u-t)) for (h,u),t in zip(top,[0]+[v for _,v in top])])
        B=scores([Reading(*singles,1,singles[1])])
        assert A.original==B.original==P and A.corrected==C
        assert A.counterflow_marginal==(Q(C,2),Q(C,2))
        assert B.counterflow_marginal==(Q(P,2),Q(P,2))
        print("Stages",n,"vs 1; V' =",A.amtd_marginal-B.amtd_marginal)
    b1,b2=[scores([Reading(9,3,1,b)]).counterflow_marginal for b in ('5.9402','5.94020000002')]
    db=difference(b2,b1)
    assert sign(db)==1
    print("Near-tie, exact decimal input; change enclosed by",display(db,26))
    b=scores([Reading('1e200','1',1,'5e199')]).counterflow_marginal
    assert 0<b[0]<b[1]<Q("1e-200")
    print("Extreme scale, marginal multiplied by 10^201",display(scaled(10**201,b)))
    full=scores([Reading(2,1,1,1),Reading(3,2,4,2)])
    half=scores([Reading(2,1,1,1),Reading(3,2,4)])
    none=scores([Reading(2,1,1),Reading(3,2,4)])
    assert full.counterflow_marginal==(Q(11,4),Q(11,4))
    assert half.free_stages==(2,) and none.free_stages==(1,2)
    assert encloses(none.counterflow_marginal,half.counterflow_marginal)
    assert encloses(half.counterflow_marginal,full.counterflow_marginal)
    assert sign(difference(half.counterflow_marginal,full.counterflow_marginal)) is None
    zero=scores([Reading(2,1,1),Reading(3,2,2,2)])
    assert zero.free_stages==()
    print("Partial observation, negative and zero adjoint checks PASS")
    for q in [Q(1),Q(2),Q(1,2),Q(3,2),Q(11,10),Q(8),Q('1e-200')]:
        a=slope_bounds(q)
        assert encloses(a,slope_bounds(q,80))
        assert overlap(a,difference((Q(1),Q(1)),slope_bounds(1/q)))
        if q!=1:
            alt=scaled(q/(q-1)**2,difference((q-1,q-1),log_bounds(q,88)))
            assert overlap(a,alt)
    for data in [[],[Reading(1,1)],[Reading(0,1)],[Reading(2,1,1,2)],[Reading(2,1,1,0)]]:
        try:scores(data)
        except ValueError:pass
        else:raise AssertionError(data)
    print("Series cross-checks and invalid measurements PASS")

if __name__=="__main__":
    check_main()
    check_points()
    print("PASS")

