"""Optional second proof of the sign tests via physical currents and elimination.
Uses the rational function field QQ(z) in SymPy. Does not call any other script.
"""
from sympy.polys.fields import field
from sympy.polys.domains import QQ
if not __debug__:raise RuntimeError("assertions required")
F,z=field('z',QQ)
s=z+2


def positive(test,v):
    p,q=v.numer,v.denom
    for poly in (p,q):
        assert poly[(0,)]>0 and min(poly.values())>=0, test
    print(f"  {test:21} reduced degrees {p.degree():2}/{q.degree():2}  positive")


def solve(m):
    print(m,"bands")
    c=1/(2*s)
    if m==3:
        t,H=s**2,s**5
        y=(s**4+2)/(2*s**4*(s**4-2))
        x=t*y
        a=F.zero
        # Every pair below is (forward integral, reverse integral) per unit w.
        center=(c*H,c*H)
        jh=(1+c*H,F.one)
        S=(H+c/2)/(H/t+c/2)
    else:
        t,H=2*s**3,8*s**8
        x=(2*s**7+s**4+1)/(8*s**9)
        y=1/(8*s**6)
        a=1/(4*s**3)
        center=(H*(c/2-a),H*c/(2*t))
        jh=(1+c*H/2+c*H/(2*t),F.one)
        S=t
    op=(H*(1-x),H*(1-y)/t)
    pm=(x*H/t+a,y*H)
    pj=(x*H,c+y*H/t)
    om=(1+a*H,F.one)
    def det(i,j):return i[0]*j[1]-i[1]*j[0]
    def heat(pair,w):return tuple(w*b for b in pair)
    def total(*pairs):return tuple(map(sum,zip(*pairs)))
    # Input and output of M, then of P, via two separate 2-by-2 systems.
    wc=1/center[1]
    I=heat(center,wc)
    if m==4:
        positive("pivot M",det(om,pm))
        wm=det(om,I)/det(om,pm)
        wo=det(I,pm)/det(om,pm)
    else:
        wm,wo=1/pm[1],F.zero
    positive("pivot P",det(pj,op))
    wp=det(pj,pm)*wm/det(pj,op)
    wj=det(op,pm)*wm/det(pj,op)
    wh=pj[1]*wj/jh[1]
    assert total(heat(om,wo),heat(pm,wm))==I
    assert total(heat(pm,wm),heat(pj,wj))==heat(op,wp)
    assert heat(jh,wh)==heat(pj,wj)
    # Sum from O, using only its incident physical rods.
    Fwd,Rev=total(heat(om,wo),heat(op,wp),heat(jh,wh))
    w=[wp,wm,wj,wh,wc]+([wo] if m==4 else [])
    for i,r in enumerate(w):positive("weight "+str(i),r)
    wmin=wp if m==4 else wc
    for r in w:
        if r!=wmin:positive("minimum margin",r-wmin)
        positive("span margin",(4 if m==4 else 2)*s**3*wmin-r)
        if m==4 and r!=wm:positive("maximum margin",wm-r)
    gain=Fwd/(Rev*S)
    gap=m-1-gain
    positive("gain - 1",gain-1)
    positive("gain derivative",gain.diff(z))
    positive("loss",gap)
    k=QQ(9,2) if m==4 else QQ(6)
    positive("loss margin",k-s*s*gap)
    assert (s*s*gap).numer.LC/(s*s*gap).denom.LC==k
    if m==4:
        cf=I[0]
        cr=2*wm*pm[1]
        positive("forward cut",cf-2*wm*pm[0])
        positive("reverse cut",cr-1)
        # Integrate the two extreme ratios after division by the low factor.
        r=QQ(101,99)**2
        scale=r*QQ(105,95)
        B=(Fwd-(scale-1)*cf)/((scale*Rev+(scale-1)*cr)*S*r)
        positive("box - 1.323",B-QQ(1323,1000))
        positive("box derivative",B.diff(z))
        diff=QQ(115576659,61257005)-B
        positive("box loss",diff)
        positive("box loss margin",QQ(5,2)-s*s*diff)
    print("PASS exact physical balances and reduced rational inequalities")


if __name__=="__main__":
    solve(3)
    solve(4)
