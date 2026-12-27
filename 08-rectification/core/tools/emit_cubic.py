"""Generate a Lean sweep proof using only the public cubic certificate."""
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from verify import check_upper

def prepare(tag):
    d=json.loads((ROOT/'data'/(tag+'_upper.json')).read_text())
    assert d["degree"]==3
    ratio,_,_=check_upper(d)
    P=d['points'];T=d['faces'];U=d['controls']
    N=d['bands'][-1]*d['scale'];pr=[10**16*x+y for x,y in P]
    assert len(set(pr))==len(P)
    E={};tab={((i,3),):i for i in range(len(P))}
    for k,(a,b,c) in enumerate(T):
        for x,y in [(a,b),(b,c),(c,a)]:E[x,y]=k
        for i in range(4):
            for j in range(4-i):
                key=tuple(sorted((v,w) for v,w in [(a,3-i-j),(b,i),(c,j)] if w))
                tab.setdefault(key,len(tab))
    def val(key):
        i=tab[tuple(sorted(key))]
        return '⟨%d,%d⟩'%tuple(U[i])
    def X(i):return '⟨%d,%d,⟨%d,%d⟩⟩'%(*P[i],*U[i])
    def B(u,v):return val([(u,2),(v,1)])+','+val([(u,1),(v,2)])
    def C(i,j,k):return val([(i,1),(j,1),(k,1)])
    bottom=sorted([(x,i) for i,(x,y) in enumerate(P) if y==0])
    right=sorted([(y,i) for i,(x,y) in enumerate(P) if x==N])
    front=[i for _,i in bottom]+[i for _,i in right[1:]]
    ops=[];states=[(0,front.copy())]
    loc=0
    for _ in T:
        for k,(u,v) in enumerate(zip(front,front[1:])):
            if (u,v) not in E:continue
            w=next(x for x in T[E[u,v]] if x!=u and x!=v)
            if pr[u]<pr[w]<pr[v]:
                act='up';a,b,c=u,w,v
            elif pr[w]>pr[v] and front[k+2]==w:
                act='down';a,b,c=u,v,w
            else:continue
            ops.extend(['.next']*max(0,k-loc)+['.prev']*max(0,loc-k))
            ops.append(f'.{act} ⟨{X(a)},{X(b)},{X(c)},{B(a,b)},{B(a,c)},{B(b,c)},{C(a,b,c)}⟩')
            if act=='up':front.insert(k+1,w)
            else:front.pop(k+1)
            loc=k;states.append((len(ops),front.copy(),loc))
            break
        else:raise ValueError("no sweep")
    ops.extend(['.prev']*loc);states[-1]=(len(ops),front,0)
    states[0]=(*states[0],0)
    return d,ops,states,X,B,ratio
def generate(tag,chunk=140,short=0,demo=False,out_dir=None):
    out_dir=out_dir or ROOT/"tmp"/"generated"
    out_dir.mkdir(parents=True,exist_ok=True)
    d,ops,states,X,B,ratio=prepare(tag)
    title=tag.title()+'Cubic'
    if demo:title='MiniCubic'
    D=d['scale'];_,a,b,L=d['bands'];A=a*D;Bnd=b*D;N=L*D
    ps=d['points'];cs=d['controls']
    F,G=cs[ps.index([N,0])];H,I=cs[ps.index([0,N])]
    assert H==0 and I==0
    ns='Diode.'+title
    out=['import Advance' if demo else 'import Border','', '/-! Curved auxiliary fields. Each segment of the sweep is checked by kernel reduction. -/',f'namespace {ns}','open Cubic Aux','noncomputable section','set_option maxRecDepth 12000','set_option maxHeartbeats 35000000','']
    cuts=list(range(0,len(states)-1,chunk))+[len(states)-1]
    if short>0:cuts=cuts[:short+1]
    memo={}
    def edge(i,j):
        if (i,j) not in memo:
            key='e'+str(len(memo))
            out.append(f'def {key} : Arc := ⟨{X(i)},{X(j)},{B(i,j)}⟩')
            memo[i,j]=key
        return memo[i,j]
    def emit(k,q):
        _,front,loc=states[q]
        arcs=[edge(i,j) for i,j in zip(front,front[1:])]
        head=','.join(arcs[:loc][::-1]);tail=','.join(arcs[loc:])
        out.append(f'def s{k} : Front := ⟨[{head}],{X(front[loc])},[{tail}]⟩')
    emit(0,0)
    for k,(p,q) in enumerate(zip(cuts,cuts[1:])):
        emit(k+1,q)
        rows=ops[states[p][0]:states[q][0]]
        out+=['',f'def t{k} : List Op :=\n  ['+',\n   '.join(rows)+']',f'private theorem ok{k} : run {A} {Bnd} s{k} t{k} = some s{k+1} := by decide +kernel','']
    j=len(cuts)-1
    def wrap(x,step):
        for i in range(j-2,-1,-1):x=step(i,x)
        return x
    out+=['def moves := '+wrap(f't{j-1}',lambda i,x:f't{i} ++ ({x})'),
          f'theorem accepted : run {A} {Bnd} s0 moves = some s{j} :=',
          '  '+wrap(f'ok{j-1}',lambda i,x:f'then_run ok{i} ({x})'),'']
    if not demo:
        out+=finish(A,Bnd,N,D,a,b,L,F,G,ratio,j)
    out+=['end',f'end {ns}','']
    file=out_dir/(title+'.lean');file.write_text('\n'.join(out),encoding='utf8',newline='\r\n')
    print(file.name,file.stat().st_size,j,'blocks',len(memo),'named arcs',flush=True)
def finish(A,Bnd,N,D,a,b,L,F,G,ratio,j):
    return [f'theorem first : initial {N} ⟨{F},{G}⟩ s0 = true := by decide +kernel',
            f'theorem last : terminal {N} ⟨0,0⟩ s{j} = true := by decide +kernel','',
            'theorem upper {V : Type} {lo hi : V} {u v : V → ℝ} {es : List (Bond V)} {f r : ℝ}',
            f'    (net : Device (law {a} {b} 63) {L} lo hi u v es f r) :',
            f'    f ≤ ({ratio.numerator} / {ratio.denominator} : ℝ)*r := by',
            f'  have q := Cubic.bound (D:={D}) (a:={a}) (d:={b}) (N:={L})',
            '    (V:=V) (lo:=lo) (hi:=hi) (u:=u) (v:=v) (es:=es) (f:=f) (r:=r)',
            '    (by decide +kernel) first accepted last (by norm_num; exact net)',
            '  push_cast at q',
            '  linarith only [q]','']
if __name__=='__main__':
    for tag in ['equal','critical']:
        generate(tag,chunk=140)

