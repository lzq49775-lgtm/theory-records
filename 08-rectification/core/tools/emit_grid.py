"""Generate the backup elementary grid proof from its public certificate."""
import json
from pathlib import Path
from fractions import Fraction
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from verify import check_upper,require

def leanout(stem,out_dir=None):
    out_dir=out_dir or ROOT/"tmp"/"generated"
    out_dir.mkdir(parents=True,exist_ok=True)
    t=json.loads((ROOT/'data'/(stem.lower()+'_grid.json')).read_text(encoding='utf-8'))
    target=check_upper(t)[0]
    require(t["degree"]==1,"not a linear grid")
    Dfg=10**14
    zz=t['controls'];p=t['points'];N=t['bands'][-1];a,d=t['bands'][1:3];sc=t['scale']
    xs=sorted(set(x for x,y in p));ys=sorted(set(y for x,y in p))
    assert len(p)==len(xs)*len(ys)
    nr=len(ys)
    assert p==[[x,y] for y in ys for x in xs]
    assert zz[len(xs)-1]==[Dfg,int(Fraction(str(target))*Dfg)] and zz[len(p)-len(xs)]==[0,0]
    out=['import StepCheck','','/-! Integer grid certificate. Generated data, checked with kernel reduction. -/','',
         'namespace Diode.'+stem+'Table','open Aux','noncomputable section','','set_option maxRecDepth 6000','set_option maxHeartbeats 3500000','']
    for j,y in enumerate(ys):
        entries=[f'⟨{x}, ⟨{f}, {g}⟩⟩' for x,(f,g) in zip(xs,zz[j*len(xs):])]
        out.append(f'def r{j} : Row := ⟨{y}, '+entries[0]+',\n  ['+',\n   '.join(entries[1:])+']⟩\n')
    out+=['def rows : List Row := ['+', '.join(f'r{j}' for j in range(1,nr))+']','']
    for j in range(nr-1):
        out += [f"private theorem ok{j} : rowOK {a*sc} {d*sc} {N*sc} r{j} r{j+1} = true := by decide +kernel"]
    out+=['']
    proof="  apply finish_grid (by decide +kernel)\n  unfold rows\n"+"".join(f"  apply append_row ok{j}\n" for j in range(nr-2))+f"  exact final_row ok{nr-2} (by decide +kernel)"
    out+=['theorem accepted : check '+f'{a} {d} {N} {sc} r0 rows = true := by',proof,'',
          f'theorem differences : df r0 rows = {Dfg} ∧ dg r0 rows = {int(Fraction(str(target))*Dfg)} := by',
          '  decide +kernel','', 'theorem upper {V : Type} {lo hi : V} {u v : V → ℝ} {es : List (Bond V)} {f r : ℝ}',
          f'    (net : Device (law {a} {d} 63) {N} lo hi u v es f r) :',
          f'    f ≤ ({Fraction(str(target)).numerator} / {Fraction(str(target)).denominator} : ℝ)*r := by',
          f'  have b := grid_bound accepted (f:=f) (r:=r) (V:=V) (lo:=lo) (hi:=hi) (u:=u) (v:=v) (es:=es) (by norm_num; exact net)',
          '  rw [differences.1,differences.2] at b','  push_cast at b','  linarith only [b]','','end','end Diode.'+stem+'Table','']
    (out_dir/(stem+'Table.lean')).write_text('\n'.join(out),encoding='utf8',newline='\r\n')
    print(stem,len(xs),len(ys))
if __name__=='__main__':
    for title in ('Critical','Equal'):
        leanout(title)
