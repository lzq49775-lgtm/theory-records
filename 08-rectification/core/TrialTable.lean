import Smooth
import Witness

/-! The smoothed six-rod bridge. All data, including the two fields and
the nominal rod multipliers, are given explicitly as rational numbers.
The two cuts may be chosen independently. -/
namespace Diode.Smooth
noncomputable section
open Bridge Bridge.Node Material

set_option maxHeartbeats 5500000
set_option maxRecDepth 2500

def U : Node → ℝ
  | v0 => 0
  | v1 => 116675/10000
  | v2 => 1623436/100000
  | v3 => 195012/10000
  | v4 => 21

def V : Node → ℝ
  | v0 => 21
  | v1 => 173634/10000
  | v2 => 1701624/100000
  | v3 => 1589684/100000
  | v4 => 0

def weight (e : Bond Node) : ℝ := (match e.a,e.b with
  | v0,v1 => 126675
  | v1,v3 => 5501025/34
  | v3,v4 => 220041/16
  | v1,v2 => 20925/2
  | v0,v2 => 45508
  | v2,v4 => 26443/5
  | _,_ => 0)/643129

theorem nominal (e : Bond Node) (he : e ∈ edges) :
    0 < weight e ∧ U e.a < U e.b ∧ V e.b < V e.a ∧
    643129*weight e*(critical e.m (u e.b)-critical e.m (u e.a))=e.f ∧
    643129*weight e*(critical e.m (v e.a)-critical e.m (v e.b))=e.r := by
  simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [U,V,u,v,weight,critical,law,Diode.ramp,hp,max_def]

def F0 (e : Bond Node) : ℝ := match e.a,e.b with
  | v0,v1 => 23647689/10290064
  | v1,v3 => 17237351817/8746554400
  | v3,v4 => 824493627/401955625
  | v1,v2 => 1580204422882353435309/5024445312500000000000
  | v0,v2 => 34442077618799605028089/15701391601562500000000
  | v2,v4 => 787608915132599283136349/314027832031250000000000
  | _,_ => 0

def R0 (e : Bond Node) : ℝ := match e.a,e.b with
  | v0,v1 => 92133261/128625800
  | v1,v3 => 1008447903/2733298250
  | v3,v4 => 356224743879260481285777/1004889062500000000000000
  | v1,v2 => 29057292/80391125
  | v0,v2 => 1196877131936905989789/3925347900390625000000
  | v2,v4 => 6696636864/10048890625
  | _,_ => 0

theorem integrate (e : Bond Node) (he : e ∈ edges) :
    F0 e=weight e*(K e.m (U e.b)-K e.m (U e.a)) ∧
    R0 e=weight e*(K e.m (V e.a)-K e.m (V e.b)) := by
  simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [U,V,F0,R0,weight,K,P,Q,ramp,poly,unit,max_def,min_def]

def low := (93737227409206147776617830629:ℝ)/21353892578125000000000000000
def high := (180438785250708827383135590009:ℝ)/170831140625000000000000000000
def worst := (249965939757883060737647548344:ℝ)/60146261750236275794378530003

def lowerSum (φ : Node → ℝ) : List (Bond Node) → ℝ
  | [] => 0
  | e::es =>
    (if φ e.b<φ e.a then 10201/10000 else 9801/10000)*F0 e*(φ e.b-φ e.a)+lowerSum φ es

def upperSum (φ : Node → ℝ) : List (Bond Node) → ℝ
  | [] => 0
  | e::es =>
    (if φ e.b<φ e.a then 9801/10000 else 10201/10000)*R0 e*(φ e.b-φ e.a)+upperSum φ es

theorem cuts (φ : Node → ℝ) (h : IsCut v0 v4 φ) :
    low ≤ lowerSum φ edges ∧ upperSum φ edges ≤ high := by
  obtain ⟨lo,hi,t⟩ := h
  simp only [edges,lowerSum,upperSum,F0,R0,lo,hi]
  rcases t v1 with a|a <;> rcases t v2 with b|b <;> rcases t v3 with c|c <;>
    norm_num [low,high,a,b,c]

theorem arithmetic : 0 < low ∧ 0 < high ∧ low/high=worst ∧
    404/99 < (41559:ℝ)/10000 ∧ 41559/10000 < worst := by
  norm_num [low,high,worst]

end
end Diode.Smooth

