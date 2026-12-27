"""Independent AMTD check.  Standard library only.  No imported HeatSplit code.

Solve simultaneously for duties q and their sensitivities by differentiating
the balance matrix, rather than propagating the proposed or corrected score.
Input tuples: shifted hot inlet H, inverse hot capacity h (0 for isothermal),
conductance K and price.  Exact rationals everywhere except formatted output.
"""
from fractions import Fraction as Q
from decimal import Decimal,localcontext

if not __debug__:
    raise RuntimeError("Run this checker without -O.")

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def solve(M,b):
    x=[]
    for i,row in enumerate(M):
        assert row[i]>0 and not any(row[i+1:])
        x.append((b[i]-dot(row,x))/row[i])
    assert all(dot(row,x)==bb for row,bb in zip(M,b))
    return x

def branch(data,w):
    w=Q(w)
    H,h,K,prices=zip(*[tuple(map(Q,entry)) for entry in data])
    n=len(data)
    L=[[Q(i>j)+Q(i==j,2) for j in range(n)] for i in range(n)]
    M=[[L[i][j]/w+(1/K[i]+h[i]/2)*(i==j) for j in range(n)] for i in range(n)]
    q=solve(M,H)
    dq=solve(M,[dot(row,q)/w**2 for row in L])
    ddq=solve(M,[2*(dot(row,dq)-dot(row,q)/w)/w**2 for row in L])
    t=a=P=local=nested=Q(0)
    stages=[]
    for i in range(n):
        u=t+q[i]/w
        A,B=H[i]-u,H[i]-q[i]*h[i]-t
        assert min(q[i],A,B)>0 and 2*q[i]==K[i]*(A+B)
        r=(u-t)/(H[i]-t)
        a=r*(u+t-a)
        P+=prices[i]*a
        local=prices[i]*r*(u+t-local)
        nested+=local
        stages.append((u,A,B,a,2*dq[i]))
        t=u
    return {'value':dot(prices,q),'total':sum(q),'slope':dot(prices,dq),
            'second':dot(prices,ddq),'printed':P,'nested':nested,'rows':stages}

def split(a,b,W,x):
    A,B=branch(a,x),branch(b,W-x)
    return {k:A[k]+(-1 if k in ('slope','printed','nested') else 1)*B[k]
            for k in A if k!='rows'}

def fmt(x,d=15):
    with localcontext() as c:
        c.prec=80
        return f"{Decimal(x.numerator)/Decimal(x.denominator):.{d}f}"

def bracket(func,lo,hi,digits=16):
    # Return two decimal grid points that bracket a root, not a uniqueness test.
    D=10**digits
    l=int(Q(lo)*D)
    h=int(Q(hi)*D)
    assert func(Q(l,D))>0>func(Q(h,D))
    while h-l>1:
        m=(h+l)//2
        v=func(Q(m,D))
        if v>0:l=m
        elif v<0:h=m
        else:return (Q(m,D),Q(m,D))
    assert func(Q(l,D))>0>func(Q(h,D))
    return (Q(l,D),Q(h,D))

def two_witnesses():
    checks=[([16,20,24],100,Q(97,100),69,25,1,Q(1687353917760,24448576639)),
            ([16]*4,124,Q(9,10),77,31,Q(7,2),Q(6221475496,80588923))]
    for ha,hb,move,base,score,cost_prime,improved in checks:
        print("\nSeries stages",len(ha),"hot inlets",ha,hb)
        for h,K in [(1,1),(0,Q(2,3))]:
            a,b=[(u,h,K,1) for u in ha],[(hb,h,K,1)]
            A,B=branch(a,1),branch(b,1)
            assert A["printed"]==B["printed"]==score
            assert B["slope"]-A["slope"]==cost_prime
            assert A["value"]+B["value"]==base<improved
            assert split(a,b,2,move)["value"]==improved
            print(" h =",h,"K =",K,"[cold out, end gaps, original term, twice true slope]")
            for row in A["rows"]+B["rows"]: print("   ",*[str(x) for x in row])
            print(" score",score,"J'(1)",cost_prime,"V(1)",base,"V("+str(move)+")",improved)
            L,U=bracket(lambda x:split(a,b,2,x)["slope"],"0.7","1.2")
            for x in (L,U):
                t=split(a,b,2,x)
                assert t["printed"]>0 and t["second"]<0
                assert t["value"]>improved
                if len(ha)==3: assert t["printed"]-2*t["slope"]==16*(2/(1+3*x))**3
            print(" V' sign +,- at",fmt(L,16),fmt(U,16),"share % at left",fmt(50*L,12))
            print(" V(left)",fmt(t0:=split(a,b,2,L)["value"]),"P_A-P_B(left)",
                  fmt(split(a,b,2,L)["printed"]))
            assert t0>improved
            if len(ha)==3: assert Q('0.966611367006')<L<U<Q('0.966611367007')
        if len(ha)==4:
            priced=[(16,1,1,p) for p in [1,1,1,2]]
            test=split(priced,[(124,1,1,Q(41,31))],2,1)
            assert test["printed"]==0 and test["slope"]==-6
            print(" Economic variant: scores equal; cost slope = 6.")

def table_b6():
    # H shifted by T0 = 130 C. Independent transcription from page 48.
    a=[(60,Q(1,50),5,1),(73,Q(1,30),7,Q(6,5)),(90,Q(1,15),10,Q(13,10)),
       (105,Q(1,25),12,Q(3,2))]
    b=[(95,Q(1,70),11,Q(3,2))]
    print("\nTable B.6. u=x/W. Values at the left endpoint are rounded.")
    values=[]
    for target,expected in [('slope','0.71411947'),('printed','0.71670622'),('nested','0.71516243')]:
        lo,hi=bracket(lambda u:split(a,b,100,100*u)[target],"0.70","0.74")
        assert fmt(lo,8)==fmt(hi,8)==expected
        s=split(a,b,100,100*lo)
        values.append(s['value'])
        print(target,'u in',fmt(lo,16),fmt(hi,16),'Tend',fmt(130+s['total']/100,9),
              'J/1000',fmt(-s['value']/1000,11),'dJ/du',fmt(-100*s['slope'],10))
    assert values[0]>values[2]>values[1]
    print("Printed rule relative objective loss in ppm",fmt(10**6*(values[0]-values[1])/values[0],8))

if __name__=="__main__":
    two_witnesses()
    table_b6()
    print("\nPASS. All comparisons use exact fractions. Root uniqueness needs the separate proofs.")
