"""Rebuild both equilibria by sweeping a hot boundary; audit a finite catalog.
No import of design.py, no numerical package, no fitted temperatures.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import accumulate, product
import json, sys
from copy import deepcopy
ROOT=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError("assertions required")


def solve(A):
    n=len(A)
    for k in range(n):
        p=next(i for i in range(k,n) if A[i][k])
        A[p],A[k]=A[k],A[p]
        v=A[k][k]
        A[k]=[x/v for x in A[k]]
        for i in range(n):
            if i==k: continue
            v=A[i][k]
            if v:A[i]=[x-v*y for x,y in zip(A[i],A[k])]
    return [row[-1] for row in A]


def sweep(cuts,K,edges,cold,hot):
    # All slopes are frozen only up to the next crossing, including
    # simultaneous events. Hot terminal is an unknown monotone load parameter.
    vertices=sorted(set(v for a,b,_,_ in edges for v in (a,b)))
    inside=[v for v in vertices if v not in (cold,hot)]
    temp=dict.fromkeys(vertices,Q(0))
    limit=cuts[-1]
    rounds=0
    while temp[hot]<limit:
        rounds+=1
        assert rounds<=len(vertices)*len(cuts)+1
        bands={v:sum(h<=u for h in cuts)-1 for v,u in temp.items()}
        A=[[Q(0)]*(len(inside)+1) for _ in inside]
        for a,b,row,w in edges:
            for u,v in [(a,b),(b,a)]:
                if u in inside:
                    i=inside.index(u)
                    A[i][i]+=w*K[row][bands[u]]
                    if v==hot:A[i][-1]+=w*K[row][bands[v]]
                    if v in inside:A[i][inside.index(v)]-=w*K[row][bands[v]]
        rate=dict(zip(inside,solve(A)))
        rate.update({cold:Q(0),hot:Q(1)})
        assert min(rate.values())>=0
        step=min((cuts[bands[v]+1]-temp[v])/s for v,s in rate.items() if s)
        assert step>0
        temp={v:temp[v]+step*rate[v] for v in vertices}
        assert min(temp.values())>=0 and max(temp.values())==temp[hot]<=limit
    return temp,rounds


def prim(cuts,K,b,x):
    assert 0<=x<=cuts[-1]
    return sum(k*max(0,min(x,z)-y) for k,y,z in zip(K[b],cuts,cuts[1:]))


def shoot(cuts,K,s,details=False):
    # An exact matched path. Traversing every cell with maximizing row
    # verifies the lower chain and the simultaneous upper comparison.
    x=Q(0); y=L=cuts[-1]
    path=[]
    assert s>=1
    while x<L and y>0:
        i=sum(u<=x for u in cuts)-1
        j=sum(u<y for u in cuts)-1
        a,b=max((k[i]/k[j],b) for b,k in K.items())
        h=min(cuts[i+1]-x,(y-cuts[j])*s/a)
        X=x+h;Y=y-a*h/s
        assert h>0 and Y>=0 and X<=L
        f=prim(cuts,K,b,X)-prim(cuts,K,b,x)
        r=prim(cuts,K,b,y)-prim(cuts,K,b,Y)
        assert f==s*r and r>0
        path.append((b,X,Y,1/r))
        x,y=X,Y
    assert len(path)<=2*len(cuts)-3
    if details:
        assert (x,y)==(L,0)
        return path
    return (y>0)-(x<L)


def read(t):
    c=[Q(0),*accumulate(map(Q,t['widths']))]
    K={k:list(map(Q,r)) for k,r in t['laws'].items()}
    rods=[(a,b,k,Q(w)) for a,b,k,w in t['rods']]
    assert all(x<y for x,y in zip(c,c[1:]))
    assert all(len(r)==len(c)-1 and min(r)>0 for r in K.values())
    assert all(a!=b and k in K and w>0 for a,b,k,w in rods)
    seen={'O'}
    for _ in rods:
        for a,b,k,w in rods:
            if a in seen or b in seen:seen.update([a,b])
    assert seen==set(t['states']) and 'H' in seen
    return c,K,rods


def measure(t,match=True,records=None,case=''):
    cuts,K,edges=read(t)
    u,rf=sweep(cuts,K,edges,'O','H')
    v,rr=sweep(cuts,K,edges,'H','O')
    if match:assert {k:(u[k],v[k]) for k in u}=={k:tuple(map(Q,w)) for k,w in t['states'].items()}
    F={k:Q(0) for k in u}
    R=F.copy()
    for a,b,k,w in edges:
        f=w*(prim(cuts,K,k,u[b])-prim(cuts,K,k,u[a]))
        r=w*(prim(cuts,K,k,v[a])-prim(cuts,K,k,v[b]))
        if match:assert min(f,r)>0
        F[a]+=f;F[b]-=f;R[a]+=r;R[b]-=r
        if records is not None:records[0].append([case,a,b,k,w,f,r])
    for k in u:
        if k not in ['O','H']:assert F[k]==R[k]==0
        if records is not None:records[1].append([case,k,u[k],v[k],F[k],R[k]])
    assert F['O']==-F['H']>0 and R['O']==-R['H']>0
    return F['O'],R['O'],rf,rr


def reduced(case,t,record):
    # Contract only degree-two series interiors. For each surviving link
    # reconstruct its pair from the currents in the supplied rod list.
    flow={(a,b):(f,r) for label,a,b,k,w,f,r in record if label==case}
    vertices=set(t['states'])
    for z in sorted(vertices-{'P','p','O','H'}):
        frm=[a for a,b in flow if b==z]
        to=[b for a,b in flow if a==z]
        if len(frm)==len(to)==1:
            a=frm[0];b=to[0]
            u=flow.pop((a,z));v=flow.pop((z,b))
            assert u==v and (a,b) not in flow and a!=b
            flow[a,b]=u
            vertices.remove(z)
    interior=sorted(vertices-{'O','H'})
    assert len(interior)==(2 if len(t['widths'])==3 else 4)
    worst=[Q(0),Q(0)]
    for bits in product((0,1),repeat=len(interior)):
        S={'O'}|{k for k,on in zip(interior,bits) if on}
        for i in (0,1):
            cost=sum(fr[i] for (a,b),fr in flow.items() if a not in S and b in S)
            worst[i]=max(worst[i],cost)
    return worst


def guarantee(F,R,S,C,g,k,h):
    # Independent geometry, conductivity and band-width relative radii in %.
    g,k,h=[Q(a,100) for a in (g,k,h)]
    lo=(1-k)*(1-h);hi=(1+k)*(1+h)
    l=(1-g)*lo;u=(1+g)*hi
    below=l*F-(u-l)*C[0]
    above=u*R+(u-l)*C[1]
    return below/(above*S*hi/lo),below,above


def trial_variations(t,F,R,S,C):
    # Stress only. The continuum guarantee is the cut proof, not sampling.
    n=0
    for mask in (1,2,5,7,11,13):
        z=deepcopy(t)
        def adj(x,i,g):return Q(x)*(1+Q(g if (i*mask+mask*mask)%17<8 else -g,100))
        z['widths']=[adj(w,i,1) for i,w in enumerate(z['widths'])]
        for p,k in enumerate(z['laws']):
            z['laws'][k]=[adj(v,4*p+i+11,1) for i,v in enumerate(z['laws'][k])]
        for i,r in enumerate(z['rods']):r[-1]=adj(r[-1],i+33,5)
        f,r,_,_=measure(z,False)
        _,lo,hi=guarantee(F,R,S,C,5,1,1)
        assert lo<=f and r<=hi
        cuts,K,_=read(z)
        assert shoot(cuts,K,S*Q(101,99)**2)>=0
        n+=1
    return n


def rejected(t):
    try:measure(t)
    except AssertionError:return
    raise AssertionError('failed to reject malformed fixture')


def controls(db):
    for case in ('three-64','four-2048'):
        for defect in range(3):
            z=deepcopy(db[case])
            if defect==0:z['rods'][2][-1]=Q(z['rods'][2][-1])*Q(101,100)
            if defect==1:z['rods'][4 if case=='three-64' else 5][2]='C'
            if defect==2:z['states']['P'][0]=Q(z['states']['P'][0])+Q(1,200)
            rejected(z)
        c,k,_=read(db[case]);s=Q(db[case]['expected']['S'])
        assert shoot(c,k,s*Q(999,1000))<0<shoot(c,k,s*Q(1001,1000))
    print("PASS corrupted geometry, unreflected label, displaced node, SP under/overpricing")
    z=deepcopy(db['three-64'])
    # Increasing every central multiplier can decrease the forward current.
    for a in z['rods']:
        if set(a[:2]).isdisjoint(('O','H','j','J')):a[-1]=Q(a[-1])*Q(105,100)
    f,r,_,_=measure(z,False)
    assert f<Q(z['expected']['F'])
    print("PASS stronger central branch lowers F:",f,"<",z['expected']['F'])


def main():
    raw=json.loads((ROOT/'data'/'devices.json').read_text())
    records=[[],[],[]]
    summary=[];ntrial=0
    for name in sorted(raw,key=lambda n:(-len(n.split('-')[0]),int(n.split('-')[1]))):
        t=raw[name]
        c,K,w=read(t)
        F,R,n1,n2=measure(t,True,records,name)
        S=Q(t['expected']['S'])
        assert (F,R)==tuple(Q(t['expected'][i]) for i in 'FR')
        for k,x,y,z in shoot(c,K,S,True):records[2].append([name,k,x,y,z])
        H=max(max(a) for a in K.values())/min(min(a) for a in K.values())
        W=max(a[3] for a in w)/min(a[3] for a in w)
        assert H==int(name.split('-')[1])
        assert all(min(row)==1 and max(row)==H for row in K.values())
        assert (len(t['states']),len(w),len(K))=={4:(8,9,3),5:(9,12,4)}[len(c)]
        assert len(set((a,b) for a,b,_,_ in w))==len(w)
        C=reduced(name,t,records[0])
        pars={k:Q(v) for k,v in t['parameters'].items()}
        d,b,e=[pars[k] for k in ('d','b','e')]
        assert C==([Q(1),Q(1)] if len(c)==4 else [max(b,2*d*(1-e)),max(1,2*(1-e))])
        G=F/(S*R)
        g0,g1=[guarantee(F,R,S,C,5,1,h)[0] for h in (0,1)]
        if name=='three-64':assert G>Q(13337,10000)>Q(4,3) and g0>Q(1082,1000) and g1>Q(1029,1000) and W<14
        if name=='four-2048':assert G>Q(20112,10000) and g0>Q(1421,1000) and g1>Q(1323,1000) and W<31
        if name=='three-62':
            assert H*Q(101,99)<64 and W*Q(105,95)<15 and g1>Q(1025,1000)
        if name=='four-2000':
            assert H*Q(101,99)<2048 and W*Q(105,95)<24 and g1>Q(1341,1000)
            assert G>Q(2027,1000)
        if name=='four-52488':assert G>Q(2517,1000)
        if name=='four-134217728':assert G>Q(2929,1000)
        print(f"{name:16} n={len(t['states'])} rods={len(w)} steps={n1}/{n2} W={float(W):.6f} S={float(S):.6f} gain={float(G):.9f} robust={float(g0):.9f}/{float(g1):.9f}")
        summary.append([name,H,W,S,F,R,G,*C,g0,g1])
        if name in ('three-64','four-2048','three-62','four-2000'):ntrial+=trial_variations(t,F,R,S,C)
    print("PASS simultaneous perturbation stress cases",ntrial)
    controls(raw)
    docs=[('rods','device,tail,head,law,weight,f,r'),('nodes','device,node,u,v,net_f,net_r'),
          ('series','device,law,end_u,end_v,weight'),('summary','device,H,W,S,F,R,gain,Cf,Cr,box510,box511')]
    for (fn,header),data in zip(docs,[*records,summary]):
        payload=header+'\n'+''.join(','.join(map(str,row))+'\n' for row in data)
        p=ROOT/'data'/(fn+'.csv')
        if '--emit' in sys.argv:p.write_text(payload,encoding='utf-8',newline='\n')
        else:assert p.read_text()==payload
    print("PASS all balances, terminal signs, common geometry, matched denominators and cuts")


if __name__=='__main__':main()
