"""Integer reconstruction, exact balance, and adversarial checks for three bands.
No Lean code, project solvers, precomputed flows or third-party modules are read.
Run with Python 3.10+. No files are written.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb
from hashlib import sha256


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def integral(row, x, y, D):
    """Direct interval overlaps. One unit of temperature occupies D ticks."""
    if y < x:
        return -integral(row, y, x, D)
    return sum(k * max(0, min(y, (i+1)*D)-max(x, i*D))
               for i, k in enumerate(row))


def sp(rows):
    """Shoot the exact maximizing-slope path and test a two-rod chain."""
    check(len(rows) == 3 and all(len(row) == 3 and min(row)>0 for row in rows), "invalid table")
    A, B, _ = rows
    # S from the candidate bilayer alone. The separate path test proves optimality.
    S = Q(integral(A, 0, 3, 2), integral(A, 3, 6, 2))
    check(S == Q(integral(B, 3, 6, 2), integral(B, 0, 3, 2)), "bilayer mismatch")
    i, j, x, y = 0, 2, Q(0), Q(3)
    cells = []
    while i < 3 and j >= 0:
        slope = max(Q(row[i],row[j]) for row in rows) / S
        step = min(i+1-x, (y-j)/slope)
        check(step>0, "empty path segment")
        X, Y = x+step, y-step*slope
        for row in rows:
            check(row[i]*(X-x) <= S*row[j]*(y-Y), "wall")
        cells.append((i,j))
        i += int(X==i+1)
        j -= int(Y==j)
        x,y = X,Y
    check((x,y)==(3,0), "bilayer not optimal")
    return S, cells


def model(n, fault=None, full=False):
    # t=4/3, z=1/D, a=1/1024, p=9/16, q=7/16. Depth-j scale is 8^(-j).
    # Physical K equals the integer integral divided by 3 D^2.
    check(type(n) is int and 1 <= n <= 400, "unsupported depth")
    D, W = 1 << (7*n+10), 1 << (4*n+20)
    A, B, C = (4*D,3,3*D), (3*D,3,4*D), (3,3*D,3)
    rows = (A,B,C)
    if fault == "zero":
        rows = (A,B,(0,3*D,0))
    S,cells = sp(rows)
    check(S == Q(8*D+3,6*D+3), "independent optimum")
    O,H,J,M = (0,3*D),(3*D,0),(D,D),(D+D//1024,2*D)
    bal = defaultdict(lambda:[0,0])
    seen = defaultdict(set)
    power = [0,0]
    count = 0
    def turn(a):
        return 3*D-a[0],3*D-a[1]

    def pair(a,b,f,r,ids,reflect=True):
        # Solve the two primitive-drop equations for positive weights.
        # The unnormalised weight num/den gives currents in ticks.
        nonlocal count
        check(0<=a[0]<b[0]<=3*D and 0<=b[1]<a[1]<=3*D, "invalid state or orientation")
        check(f>0 and r>0, "nonpositive pair")
        def drops(a,b,m):
            return integral(rows[m],a[0],b[0],D),integral(rows[m],b[1],a[1],D)
        if len(ids)==2:
            (x,y),(X,Y) = (drops(a,b,m) for m in ids)
            nums,den = (X*r-Y*f, y*f-x*r), X*y-x*Y
        else:
            nums,den = (r,), drops(a,b,ids[0])[1]
        check(min(nums)>0 and den>0, "nonpositive weight")
        for mirror in range(1+int(reflect)):
            u,v = (turn(b),turn(a)) if mirror else (a,b)
            F,R = 0,0
            for num,idx in zip(nums,ids):
                m = (1,0,2)[idx] if mirror and fault!="mirror" else idx
                x,y = drops(u,v,m)
                F += num*x
                R += (num + int(fault=="geometry" and count==0))*y
                count += 1
            if fault=="sign" and mirror:
                R = -R
            check(F==den*f and R==den*r, "wrong actual rod currents")
            bal[u][0]+=f
            bal[u][1]+=r
            bal[v][0]-=f
            bal[v][1]-=r
            power[0]+=f*(v[0]-u[0])
            power[1]+=r*(u[1]-v[1])
            seen[u].add(v)
            seen[v].add(u)

    def node(j,k):
        # j levels, k left moves. Repeated points can be merged by linearity.
        h,g = 9**k*7**(j-k), 7**k*9**(j-k)
        return ((D-(h<<(7*(n-j)+10)),2*D+(g<<(7*(n-j)+10))),
                h<<(4*(n-j)+20),g<<(4*(n-j)+20))

    F=R=0
    for j in range(n+1):
        for path in range(2**j if full else j+1):
            k = path.bit_count() if full else path
            weight = 1 if full else comb(j,k)
            a,f,r = node(j,k)
            if j<n:
                for h in (k,k+1):
                    b,u,v = node(j+1,h)
                    pair(a,b,weight*u,weight*v,(1,0))
            elif f>=r:
                pair(a,J,weight*f,weight*r,(1,0))
                pair(J,H,weight*f,weight*r,(0,2))
            else:
                pair(a,M,weight*f,weight*r,(1,0))
                F+=weight*f
                R+=weight*r
    check((F+W-R)**2 * 64**n <= W*W * 63**n, "overlap")
    inject = W//1024
    common = R+inject
    check(common%512==0, "unit error")
    middle = common*511//512
    pair(O,M,middle-F,inject,(1,2))
    if fault!="omit":
        pair(M,turn(M),middle,common,(2,),False)
    f,r=bal[O]
    check(bal[H]==[-f,-r] and f>0 and r>0, "terminal balance")
    check(all(value==[0,0] for a,value in bal.items() if a not in (O,H)), "nodal balance")
    check(power==[3*D*f,3*D*r], "power")
    check(f==2*(W-F)+middle and r==2*(W-R)+common, "terminal formulas")
    have,stack={O},[O]
    while stack:
        for b in seen[stack.pop()]-have:
            have.add(b)
            stack.append(b)
    check(len(have)==len(bal), "disconnected")
    gain = Q(max(f,r),min(f,r))/S
    check(gain<3, "upper bound")
    hsh = sha256(f"{f} {r} {W} {S} {gain}".encode()).hexdigest()
    return gain,len(bal),count,hsh,cells


def main():
    for j in range(1,8):
        a,b = model(j),model(j,full=True)
        check(a[:2]==b[:2] and a[3:]==b[3:], "merging changed results")
    print("Depths 1..7: full expansion agrees with multiplicity compression (including ties).")
    for fault in ["zero","mirror","sign","geometry","omit"]:
        try:
            model(4,fault)
        except ValueError as e:
            print("Rejected",fault,"/",e)
        else:
            raise RuntimeError("undetected "+fault)
    # The small-z denominator formula need not hold for z>1.
    try:
        sp(((4,6,3),(3,6,4),(6,3,6)))
    except ValueError as e:
        print("Out-of-range z=2 rejected /",e)
    else:
        raise RuntimeError("test failed")
    for j in (4,31,183):
        gain,nodes,rods,digest,cells=model(j)
        lo = (gain*10**10).__floor__()
        check(Q(lo,10**10)<gain<Q(lo+1,10**10), "rounding")
        print(f"depth={j} nodes={nodes} rods={rods} z=2^-{7*j+10} path={cells}")
        print(f"{lo}/10^10 < gain < {lo+1}/10^10  digest={digest}")
        if j==183:
            check(gain>Q(41,20), "expected gain above 2.05")
    print("PASS")
if __name__=="__main__":
    main()
