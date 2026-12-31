"""Generate the exact table, device and states. No numerical optimizer."""
from fractions import Fraction as Q
from pathlib import Path
import json
ROOT = Path(__file__).resolve().parents[1]


def design(m,H,t,c,y,a=0):
    H,t,c,y,a = [Q(r) for r in (H,t,c,y,a)]
    L = 2+c
    widths = [1,c,1] if m==3 else [1,c/2,c/2,1]
    rows = {'C':[H]+[1]*(m-2)+[H/t]}
    rows['D'] = rows['C'][::-1]
    if m==3:
        rows['U'] = [1,H,1]
    else:
        rows['A'] = [1,H,H/t,1]
        rows['B'] = rows['A'][::-1]
    D = 1+sum(w*k for w,k in zip(widths[1:-1],rows['U' if m==3 else 'A'][1:-1]))
    x = D*(y+c*t/H)/t
    alpha = t*(1-x)/(1-y)
    d = (x+t*a/H)/(t*y)
    b = Q(1) if m==3 else t*(1-2*a/c)
    e = Q(0) if m==3 else (b-d)/(1+a*H-d)
    j = (1-e)*(alpha-d)/(D-alpha)
    assert 0<y<x<1 and 0<=a<c/2 and 0<d<alpha<D and 0<=e<1
    if m==3: assert d==b==1 and x==t*y
    else: assert d<b<1+a*H
    st={'O':(0,L),'P':(1-x,1+c+y),'J':(1,1),'M':(1+a,1+c)}
    mirror={'O':'H','P':'p','J':'j','M':'m'}
    for i,z in mirror.items():st[z]=[L-k for k in st[i]]
    edges=[('O','P','C',(1-e+j)*t/(H*(1-y))),
           ('P','J','C',j*D/(H*x)),
           ('J','H','U' if m==3 else 'A',j),
           ('P','M','D',(1-e)/(H*y))]
    if m==4: edges.append(('O','M','A',e))
    mirror.update({'H':'O'})
    reflect=dict(C='D',D='C',A='B',B='A',U='U')
    edges+=[(mirror[v],mirror[u],reflect[k],w) for u,v,k,w in edges]
    if m==3:
        edges.append(('M','m','U',1/(H*c)))
    else:
        st['Z']=(L/2,L/2)
        edges.extend([('M','Z','A',2*t/(H*c)),('Z','m','B',2*t/(H*c))])
    S=(2*t+c*t/H)/(2+c*t/H) if m==3 else t
    return dict(widths=widths,laws=rows,states=st,rods=edges,
                parameters=dict(H=H,t=t,c=c,y=y,x=x,a=a,D=D,alpha=alpha,d=d,b=b,e=e,j=j),
                expected=dict(F=b+2*D*j,R=1+2*j,S=S))


def nine(H,t,D):
    H,t,D=map(Q,(H,t,D))
    c=(D-1)/H
    y=c*t/H*D/(t*t-D)
    return design(3,H,t,c,y)


def twelve(s):
    s=Q(s)
    return design(4,8*s**8,2*s**3,1/(2*s),1/(8*s**6),1/(4*s**3))


def catalog():
    x={f"three-{H}":nine(H,t,D) for H,t,D in
       [(16,2,3),(32,3,6),(64,5,13),(100,6,19),(256,8,41),(1000,15,125)]}
    x["three-62"]=nine(62,5,13)
    x["four-2000"]=design(4,2000,18,Q(1,4),Q(1,400),Q(1,25))
    for s in (2,3,4,8):
        x[f"four-{8*s**8}"]=twelve(s)
    return x


if __name__=="__main__":
    payload=json.dumps(catalog(),default=str,indent=2,sort_keys=True)+"\n"
    (ROOT/"data"/"devices.json").write_text(payload,encoding='utf-8',newline='\n')
    print("Generated",len(catalog()),"rational devices.")
