"""Depth dependence at *one fixed* five-band table. Standard library only."""
from replay import Q, design,verify,tails,shoot
from device import injection_margin
if not __debug__: raise SystemExit("use without -O")
a=Q(1,256)
z=a*Q(2,5)*Q(1,8)**301/64
base=None
max_overlap=Q(0)
for d in [1,21,81,141,171,201,301]:
    rows,pts,edges=design(depth=d,z=z)
    if base is None:base=rows
    assert base==rows
    S,_=shoot(rows)
    F,E=tails(d,19,Q(4,3))
    max_overlap=max(max_overlap,F+E)
    assert F+E<1-2*a and injection_margin(2,Q(7,5),a,z,F,E)[1]>0
    f,r=verify((rows,pts,edges))
    assert F==E and (f,r)==(1-2*a+4*(1-F),1+4*E)
    g=f/r/S
    if d==301:assert Q(3423,1000)<g<Q(3424,1000)
    print(f"d={d:3d} V={len(pts):5d} rods={len(edges):5d} F=E={float(E):.9f} R/S={float(g):.10f}")
contrast=max(map(max,rows))/min(map(min,rows))
assert contrast==Q(7,5)/z**2
assert 10**553 < contrast < 10**554
assert z==Q(1,5*2**916)
assert max_overlap==Q(6,7)
print("Seven actual leaf sets: max F+E = 6/7 < 127/128")
print("z = 1/(5*2^916)")
print("contrast is between 10^%d and 10^%d"%(len(str(contrast.numerator//contrast.denominator))-1,len(str(contrast.numerator//contrast.denominator))))
print("PASS constant table, 3423/1000 < last gain < 3424/1000")
