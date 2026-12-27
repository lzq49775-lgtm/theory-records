from pathlib import Path
import json
import sys
ROOT=Path(__file__).resolve().parents[1]
def lean(title,count=50,small=False,out_dir=None):
    out_dir=out_dir or ROOT/"tmp"/"generated"
    out_dir.mkdir(parents=True,exist_ok=True)
    data=json.loads((ROOT/'data'/(title.lower()+'_ladder.json')).read_text())
    _,a,d,L=data['bands']
    D=data['temp_scale']
    points=data['nodes']
    E=data['edges']
    T=data['totals']
    n=45061974 if title=='Critical' else 19608977
    assert n*T[1]<T[0]*10**7
    stem=title+'Ladder'
    out=['import Ledger','', '/-! Rational flow witness. All arithmetic is checked by the Lean kernel. -/',f'namespace Diode.{stem}','open Ledger Material','noncomputable section','set_option maxRecDepth 12000','set_option maxHeartbeats 12000000','']
    out.extend([f'def D : ℤ := {D}',f'def F : ℤ := {T[0]}',f'def R : ℤ := {T[1]}',''])
    H=len(points)-1
    out.extend(f'def z{i} : Pt := ⟨{x},{y}⟩'for i,(x,y) in enumerate(points))
    ledger={0:T}
    out.append(f'def p0 : List Packet := [⟨source D {L},F,R⟩]')
    def tick(i,f,r):
        u,v=ledger.get(i,(0,0))
        ledger[i]=(u+f,v+r)
        if ledger[i]==(0,0):del ledger[i]
    groups=[E[i:i+count] for i in range(0,len(E),count)]
    for k,edges in enumerate(groups):
        for i,j,m,f,r in edges:
            tick(i,-f,-r);tick(j,f,r)
        out.append('')
        out.append(f'def e{k} : List Edge :=\n  ['+',\n   '.join(f'⟨z{i},z{j},{m},{f},{r}⟩' for i,j,m,f,r in edges)+']')
        if k==len(groups)-1:
            assert ledger=={H:tuple(T)}
            out.append(f'def p{k+1} : List Packet := [⟨sink D {L},F,R⟩]')
        else:
            out.append(f'def p{k+1} : List Packet :=\n  ['+',\n   '.join(f'⟨z{i},{f},{r}⟩' for i,(f,r) in ledger.items())+']')
        out.append(f'private theorem ok{k} : verified {a} {d} D {L} p{k} e{k} p{k+1} = true := by decide +kernel')
        if small:break
    j=len(groups)
    def wrap(x,step):
        for i in range(j-2,-1,-1):x=step(i,x)
        return x
    if not small:
        out+=['','def network := '+wrap(f'e{j-1}',lambda i,x:f'e{i} ++ ({x})'),'',
              f'theorem accepted : verified {a} {d} D {L} p0 network p{j} = true :=',
              '  '+wrap(f'ok{j-1}',lambda i,x:f'chain ok{i} ({x})'),'',
              f'theorem checked : Device (law {a} {d} 63) {L} (source D {L}) (sink D {L}) (U D {L}) (V D {L})',
              '    (network.map Edge.bond) F R := by',
              f'  exact_mod_cast (sound (f:=F) (r:=R) (D:=D) (L:={L}) (by decide +kernel) (by decide +kernel) accepted)','',
              f'theorem lower : ∃ f r : ℝ, Device (law {a} {d} 63) {L} (source D {L}) (sink D {L}) (U D {L}) (V D {L})',
              f'    (network.map Edge.bond) f r ∧ 0 < r ∧ {n}/10000000 < f/r := by',
              '  have h := witness (n:='+str(n)+') (q:=10000000) (f:=F) (r:=R) (D:=D) (L:='+str(L)+')',
              '    (by decide +kernel) (by decide +kernel) accepted (by decide +kernel)',
              '  push_cast at h',
              '  exact h']
    out+=['','end',f'end Diode.{stem}','']
    (out_dir/(stem+'.lean')).write_text('\n'.join(out),encoding='utf8',newline='\r\n')
if __name__=='__main__':
    lean('Critical');lean('Equal')

