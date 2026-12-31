"""Regression checks for block histories and exact JSON output. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import solver as s

if not __debug__: raise SystemExit("enable assertions")

def forest(X,c,ids):
    """Independent leaf removal on the projected, dummy-augmented graph."""
    z=[d-sum(col) for d,col in zip(c,zip(*X))]
    assert all(0<=v<=d for v,d in zip(z,c))
    assert all(v==d for j,(v,d) in enumerate(zip(z,c)) if j not in ids)
    edges={(i,~j) for i,row in enumerate(X+[z]) for j in ids if row[j]}
    while edges:
        counts=Counter(t for edge in edges for t in edge)
        rest={e for e in edges if min(counts[t] for t in e)>1}
        if rest==edges: return False
        edges=rest
    return True

def history(b,c,z,n):
    old,exit,split=({j for j,(u,v) in enumerate(zip(x,y)) if 0<u<v}
                    for x,y in [(c,b),(z,b),(z,c)])
    assert all(0<=r<=u<=d for d,u,r in zip(b,c,z))
    assert exit-old<=split and len(split)<=n and len(exit)<=len(old)+n
    return len(exit),len(split),len(exit-old)

def transitions():
    a=[1,1,1,3,2,7]
    b=[5]*3
    f=[2000,200,20,2,1,0]
    val,X=s.solve(a,b,f,2)
    assert val==2223==s.charge(X,f)
    c,z=([d-sum(col) for d,col in zip(b,zip(*X[:k]))] for k in [3,5])
    assert c==[4,4,4] and z==[1,2,4]
    assert history(b,c,z,2)==(3,2,0)
    assert [rows for rows,_,_ in next(s.schedule(f,2))]==[[0],[1],[2],[3,4]]
    st=Counter()
    Y=s.block([Q(3),Q(2)],c,[Q(2),Q(1)],[0,1],[Q(2),Q(1)],2,st)
    assert st["exact"]==1 and Y==X[3:5] and forest(Y,c,[0,1,2])
    assert history([4]*3,c,z,2)==(2,2,2)
    assert history([4,5,5],c,z,2)==(3,2,1)
    assert not forest([[1,1]],[2,2],[0,1])  # Feasible, two splits, one real row.
    print("H=2 projected columns 3, entry 4 4 4, exit 1 2 4, original/local/new 3/2/0, cost",val)
    print("Same transition with other original demands: 2/2/2 and 3/2/1. Rejected a four-cycle.")
    nr=nh=0
    for c in product(range(1,4),repeat=3):
        for n in [1,2]:
            for a in product(range(1,4),repeat=n):
                if sum(a)>sum(c): continue
                f=list(range(n,0,-1))
                Y=s.blank(a,c)
                s.sweep(Y,a,list(c),range(n))
                G=s.charge(Y,f)
                q=min(len(c),G//min(f))
                ids=sorted(range(len(c)),key=lambda j:(-c[j],j))[:q]
                X=s.exact(a,c,f,G)
                assert list(map(sum,X))==list(a) and forest(X,c,ids)
                z=[d-sum(col) for d,col in zip(c,zip(*X))]
                nr+=1
                for d in product([0,1],repeat=3):
                    # Also include one exhausted column, absent from the projection.
                    b=[u+t for u,t in zip(c,d)]+[1]
                    history(b,[*c,0],[*z,0],n)
                    nh+=1
    print("Projected forests",nr,"entry histories",nh,"including zero slack and exhausted columns")

def decimal_io():
    # Build expected strings algebraically, without converting a giant int.
    getlimit=getattr(sys,"get_int_max_str_digits",lambda:0)
    initial=getlimit()
    def call(options,obj):
        cp=subprocess.run([sys.executable,"-B","-S",*options,str(Path(__file__).with_name("solver.py"))],
                          input=json.dumps(obj),text=True,capture_output=True,check=True)
        return json.loads(cp.stdout)
    cases=[([],2150)] if not initial or initial>=2151 else []
    if hasattr(sys,"get_int_max_str_digits"):
        cases.append((["-X","int_max_str_digits=640"],320))
    for flags,d in cases:
        T="1"+"0"*d
        U="1"+"0"*(d-1)+"1"
        V="1"+"0"*(d-1)+"2"
        D=U+"0"*d
        obj=dict(supply=[1,1],demand=[2],fee=["1/"+T,"1/"+U],H=2)
        item=call(flags,obj)
        assert item["cost"]=="2"+"0"*(d-1)+"1/"+D
        assert item["flow"]==[["1"],["1"]]
        obj=dict(supply=[V+"/"+U,"1/"+T],demand=[U+"/"+T,"1/"+U],fee=[2,1],H=2)
        item=call(flags,obj)
        assert item["flow"]==[[V+"/"+U,"0"],["1/"+D,"1/"+U]]
        assert item["cost"]=="4"
        # A large H affects the rational bound even for an all-free instance.
        item=call(flags,dict(supply=[1],demand=[1],fee=[0],H=10**d))
        u=10**d
        num=4*u**4+9*u**3+23*u**2+18*u+9
        bound=Q(num,3*u**4)
        def chunks(v):
            k=0
            for i in range(0,len(v),8):
                part=v[i:i+8]
                k=k*10**len(part)+int(part)
            return k
        assert Q(*map(chunks,item["bound"].split("/")))==bound
        print("JSON exact cost and flow with",2*d+1,"denominator digits, exact large bound")
    for n in [1,9,640,4300,4301,9000]:
        t=10**n
        assert s._integer_text(-t)=="-1"+"0"*n
        assert s._rational_text(Q(t+7,t))=="1"+"0"*(n-1)+"7/1"+"0"*n
    assert getlimit()==initial
    assert s._rational_text(Q(0))=="0"
    assert s._rational_text(Q(-6,8))=="-3/4"
    print("Output conversion through 9001 digits, process limit unchanged")

if __name__=="__main__":
    transitions()
    decimal_io()
    print("PASS")
