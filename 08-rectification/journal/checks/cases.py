"""Exact reconstruction of the four bridge examples and plotted families.
All inputs are parameters, not measured data. No earlier project scripts needed.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import accumulate, product
import sys

root=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError("assertions required")
def table(m,H,t,c):
    widths=[1,c,1] if m==3 else [1,c/2,c/2,1]
    K={'C':[H]+[1]*(m-2)+[H/t]}
    K['D']=K['C'][::-1]
    if m==3: K['U']=[1,H,1]
    else:
        K['A']=[1,H,H/t,1];K['B']=K['A'][::-1]
    assert all(min(r)==1 and max(r)==H for r in K.values())
    return [Q(0),*accumulate(widths)],K

def benchmark(cuts,K,S):
    u=Q(0);v=L=cuts[-1]
    answer=[]
    while u<L and v:
        i=sum(x<=u for x in cuts)-1
        j=sum(x<v for x in cuts)-1
        a=max(Q(r[i])/r[j] for r in K.values())
        key=next(b for b,r in K.items() if r[i]==a*r[j])
        dx=min(cuts[i+1]-u,(v-cuts[j])*S/a)
        dy=a*dx/S
        assert min(dx,dy)>0
        u+=dx;v-=dy
        answer.append((key,u,v,1/(dy*K[key][j])))
    assert (u,v)==(L,0) and len(answer)<=2*len(cuts)-3
    return answer

def bounds(F,R,S,CF,CR,width=True):
    low,high=Q(99,100)**(1+width),Q(101,100)**(1+width)
    l,h=Q(95,100)*low,Q(105,100)*high
    return ((l*F-(h-l)*CF)*low)/((h*R+(h-l)*CR)*S*high)

def bridge(m,H,t,c,a=0,y=0):
    H,t,c,a,y=map(Q,(H,t,c,a,y))
    cuts,K=table(m,H,t,c)
    L=cuts[-1]
    V='U' if m==3 else 'A'
    def prim(k,x):
        return sum(d*max(0,min(x,v)-u) for d,u,v in zip(K[k],cuts,cuts[1:]))
    B=prim(V,L)-prim(V,1)
    if m==3:y=c*t*B/(H*(t**2-B))
    x=B*(y+c*t/H)/t
    assert 0<y<x<1 and 0<=a<c/2 and 1<t<H
    def mirror(pos):return tuple(L-u for u in pos)
    T={'O':(0,L),'H':(L,0),'P':(1-x,1+c+y),'M':(1+a,1+c),'J':(1,1)}
    for k in 'PMJ':T[k.lower()]=mirror(T[k])
    if m==4:T['Z']=(L/2,L/2)
    def drop(k,pair):
        (u,v),(X,Y)=[T[i] for i in pair]
        out=prim(k,X)-prim(k,u),prim(k,v)-prim(k,Y)
        assert min(out)>0
        return out
    # Eliminate at M and P using the two current equations.
    def det(u,v):return u[0]*v[1]-u[1]*v[0]
    op,pj,pm=drop('C','OP'),drop('C','PJ'),drop('D','PM')
    centroid=[('Mm','U',1/(H*c))] if m==3 else [('MZ','A',2*t/(H*c)),('Zm','B',2*t/(H*c))]
    path,law,wc=centroid[0]
    I=tuple(wc*f for f in drop(law,path))
    assert I[1]==1
    if m==3:
        wm,wo=1/pm[1],0
    else:
        om=drop('A','OM')
        wm,wo=det(om,I)/det(om,pm),det(I,pm)/det(om,pm)
    wp=wm*det(pj,pm)/det(pj,op)
    wj=wm*det(op,pm)/det(pj,op)
    wh=wj*pj[1]
    edges=[('OP','C',wp),('PJ','C',wj),('JH',V,wh),('PM','D',wm)]
    if m==4:edges.append(('OM','A',wo))
    labels={'C':'D','D':'C','U':'U','A':'B','B':'A'}
    dual=dict(zip('OPJMH','HpjmO'))
    edges+=[(dual[v]+dual[u],labels[k],w) for (u,v),k,w in edges]
    edges+=centroid
    sign={i:[0,0] for i in T};records=[]
    seen={'O'}
    for pair,k,w in edges:
        assert w>0
        u,v=pair
        f,r=[w*j for j in drop(k,pair)]
        records.append((pair,k,w,f,r))
        for i,z in enumerate((f,r)):
            sign[u][i]+=z;sign[v][i]-=z
    for _ in T:
        for (u,v),*_ in records:
            if u in seen or v in seen:seen.update([u,v])
    assert seen==set(T) and all(sign[q]==[0,0] for q in T if q not in 'OH')
    assert (len(T),len(edges))=={3:(8,9),4:(9,12)}[m]
    F,R=sign['O']
    assert F>R>0 and sign['H']==[-F,-R]
    # Suppress degree-two interior vertices directly on the rod list.
    flow={pair:(f,r) for pair,k,w,f,r in records}
    interior=sorted(set(T)-set('OH'))
    for j in interior.copy():
        incident=[a for a in flow if j in a]
        if len(incident)==2:
            A,C=sorted(incident,key=lambda a:a[0]==j)
            assert A[1]==C[0]==j and flow[A]==flow[C]
            flow[A[0]+C[1]]=flow.pop(A)
            del flow[C];interior.remove(j)
    sets=[{'O'}|{i for i,on in zip(interior,bits) if on} for bits in product((False,True),repeat=len(interior))]
    CF,CR=[max(sum(q[i] for (u,v),q in flow.items() if u not in Z and v in Z) for Z in sets) for i in (0,1)]
    S=t if m==4 else (H+c/2)/(H/t+c/2)
    chain=benchmark(cuts,K,S)
    weights=[w for _,_,w in edges]
    W=max(weights)/min(weights)
    return (m,H,t,c,a,x,y,W,S,F,R,F/R/S,CF,CR,bounds(F,R,S,CF,CR,False),bounds(F,R,S,CF,CR)),records,chain,T

def family(m,s):
    s=Q(s)
    if m==3:return bridge(3,s**5,s**2,1/(2*s))
    return bridge(4,8*s**8,2*s**3,1/(2*s),1/(4*s**3),1/(8*s**6))

def examples():
    return [bridge(3,64,5,Q(3,16)),family(4,2),bridge(3,62,5,Q(6,31)),
            bridge(4,2000,18,Q(1,4),Q(1,25),Q(1,400))]

def write(name,header,lines):
    data=header+'\n'+''.join(','.join(map(str,row))+'\n' for row in lines)
    path=root/'evidence'/(name+'.csv')
    if '--emit' in sys.argv:path.write_text(data,encoding='utf8',newline='\n')
    else:assert path.read_text(encoding='utf8')==data
def main():
    cases=examples()
    for (row,rods,chain,T),bound,robust in zip(cases,[Q(4,3),Q(2011,1000),Q(1329,1000),Q(2027,1000)],[1029,1323,1025,1341]):
        m,H,t,c,a,x,y,W,S,F,R,g,CF,CR,b0,b=row
        assert g>bound and b>Q(robust,1000)
        assert g>Q({64:13337,62:13291,2048:20112,2000:20276}[H],10000)
        if H==62:assert H*Q(101,99)<64 and W*Q(105,95)<15
        if H==2000:assert H*Q(101,99)<2048 and W*Q(105,95)<24
        print('span',H,'rods',len(rods),'W',round(float(W),6),'S',S,'g',g,'error floor',round(float(b),9))
    write('cases','m,span,t,c,a,x,y,W,S,F,R,g,CF,CR,errors510,errors511',[r for r,*_ in cases])
    write('rods','span,link,law,weight,forward,reverse',[(z[1],*l) for z,E,_,_ in cases for l in E])
    write('states','span,node,u,v',[(z[1],k,*x) for z,_,_,T in cases for k,x in T.items()])
    write('chains','span,law,u_end,v_end,weight',[(z[1],*l) for z,_,C,_ in cases for l in C])
    for m in (3,4):
        g0=0
        for i in range(16,65):
            s=Q(i,8);r=family(m,s)[0]
            assert 1<r[11] and g0<r[11]<m-1 and r[7]<(2 if m==3 else 4)*s**3
            assert (m-1-r[11])*s*s<(6 if m==3 else Q(9,2))
            g0=r[11]
            if m==4:assert r[-1]>Q(1323,1000)
    print('PASS four complete devices, 42 physical rods, all vertex balances, SP chains and reduced cuts')
    print('PASS 98 plotted family samples, not a proof over the continuum')
if __name__=='__main__':main()
