"""Exact controls for full trees, absorbing walls and the direct last injection."""
from device import design,injection_margin
from replay import Q,tails,verify,shoot
from itertools import product
if not __debug__: raise SystemExit("use without -O")

def scale(t,h,a,d):
    return a*(t-1)*min((t-h)/(h*(t-1)),1/(1+h))**d/64

def examine(d,B,h,a,z=None):
    t=Q(2)
    if z is None: z=scale(t,h,a,d)
    assert 0<z<=scale(t,h,a,d)
    F,E=tails(d,B,h)
    lam,margin=injection_margin(1,t,a,z,F,E)
    target=(1-2*a-F)/E
    # Direct integration on the three bands, independent of the surplus routine.
    k=1-z
    rates=[(t*k+a*(t+1)*z)/k,(k+a*(t+1)*z)/(t*k),(k*z+a*k)/(k*z)]
    assert min(rates)==rates[1]==lam and rates[2]>(1+h)**d>=target
    assert E>0 and margin==(target-lam)*E
    try: data=design(1,d,t,h,a,B,z)
    except ValueError as exc:
        assert margin<0 and str(exc)=="last injection below B on actual leaves"
        return target,lam,"rejected"
    assert margin>=0
    K,V,rods=data
    assert verify(data)==(1-2*a+2*(1-F),1+2*E)
    assert 1<shoot(K)[0]<t
    links=[b for u,v,b,w in rods if u==0 and V[v]==(1+a,2)]
    assert links==([1] if margin==0 else [1,2])
    return target,lam,"one B" if margin==0 else "B+C"

def unmerged(d,B,h):
    # Enumerate actual leaf strings, before any merging or dynamic programming.
    stack=[(0,0,Q(1),Q(1))]
    F=E=Q(0)
    while stack:
        l,k,f,r=stack.pop()
        if l+k==d or abs(l-k)==B:
            if f<r: F+=f
            else: E+=r
        else:
            stack.extend([(l+1,k,f*h/(1+h),r/(1+h)),(l,k+1,f/(1+h),r*h/(1+h))])
    return F,E

def main():
    a=Q(1,8)
    h=Q(3,2)
    full=sum(tails(100,101,h))
    assert full**2<=(Q(24,25)**100)<Q(1,16)
    assert tails(100,1,h)==(Q(2,5),Q(2,5))
    target,lam,kind=examine(100,1,h,a)
    assert target==Q(7,8) and lam<target<1 and kind=="B+C"
    print("d=100: full overlap < 1/4. B=1: overlap 4/5 > 3/4, target 7/8 < 1, B+C feasible")
    target,lam,kind=examine(1,1,Q(10001,10000),a)
    assert target==Q(20003,40000) and lam==Q(5117131,10230512) and kind=="rejected"
    print("d=1: target",target,"< B rate",lam,kind)
    h=Q(1000001,1000000)
    z=Q(1,100000)
    a0=(h-Q(1,2))/(2*(1+h)+3*z/(2*(1-z)))
    assert 0<a0<a
    # Exact crossing of the B endpoint for an early stop at depth one.
    for offset,expected in zip((-1,0,1),("B+C","one B","rejected")):
        aa=a0+Q(offset,10**9)
        assert 0<aa<=a
        target,lam,kind=examine(2,1,h,aa,z)
        assert kind==expected
        print("d=2 B=1, a =",aa,"target",("<" if target<lam else "=" if target==lam else ">"),"B rate,",kind)
    count=0
    for h,d,B in product([Q(17,16),Q(4,3),Q(3,2)],range(1,10),range(1,11)):
        F,E=tails(d,B,h)
        assert (F,E)==unmerged(d,B,h)
        lower=2/(1+h**B)
        assert lower<=F+E<1
        assert (F+E-lower)**2<=(4*h/(1+h)**2)**d
        count+=1
    print("Overlaps checked by enumeration and absorbing recursion:",count)
    # Parameter-only guarantee. This deliberately avoids constructing a huge network.
    eta=Q(1,8)
    h=1+eta/2
    d,B=9000,84
    assert 2/(1+h**B)<=eta/2
    assert (4*h/(1+h)**2)**d<=(eta/2)**2
    assert eta<1-2*eta/8
    print("Parameter certificate only: eta=1/8 d=9000 B=84 guarantees actual overlap <= eta")
    print("PASS full and stopped trees, exact last-link boundary and overlap budget")

if __name__=="__main__": main()
