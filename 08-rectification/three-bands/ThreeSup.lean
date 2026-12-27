import ThreeAssembly

/-! Both suprema, in the original network model. -/
namespace Diode.Three
noncomputable section
open Bands Material

variable {ι : Type} {d : Table ι} {S T : ℝ}

theorem optimum_le (s : d.Optimal S) (u : d.Optimal T) : S ≤ T := by
  have k := u.2.2 _ _ s.2.1.sp s.1 zero_lt_one
  apply le_trans _ k
  rw [ratio,le_div_iff₀ (lt_min s.1 zero_lt_one)]
  exact (mul_le_of_le_one_right s.1.le (min_le_right _ _)).trans (le_max_left _ _)

theorem optimum_unique (s : d.Optimal S) (u : d.Optimal T) : S = T :=
  le_antisymm (optimum_le s u) (optimum_le u s)

def rates (d : Table ι) : Set ℝ := {q | ∃ f r, d.Network f r ∧ q = ratio f r}
def G (d : Table ι) : ℝ := sSup (rates d)

theorem nonempty_rates (d : Table ι) [Nonempty ι] : (rates d).Nonempty := by
  let m : ι := Classical.arbitrary ι
  let f := d.K m d.L - d.K m 0
  have pos : 0 < f := sub_pos.mpr (d.strict m d.Lpos)
  let u : Bool → ℝ := fun b => if b then d.L else 0
  let v : Bool → ℝ := fun b => if b then 0 else d.L
  refine ⟨ratio f f,f,f,⟨pos,pos,Bool,false,true,u,v,[⟨false,true,m,1⟩],?_⟩,rfl⟩
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  · intro b; cases b <;> simp [u,v,d.Lpos.le]
  · simp
  · intro φ; simp [Table.form,u,f]
  · intro φ; simp [Table.form,v,f]; ring

theorem cap [Fintype ι] [Nonempty ι] (n : d.N = 3) (s : d.Optimal S) :
    ∀ q ∈ rates d, q ≤ 3*S := by
  obtain ⟨T,h,k⟩ := d.limit
  rw [optimum_unique h s] at k
  rintro _ ⟨f,r,w,rfl⟩
  have e := k f r w
  rw [show Table.factor d.N = 3 by rw [n];rfl] at e
  norm_num at e
  exact e

theorem graph_bounds [Fintype ι] [Nonempty ι] (n : d.N = 3) (s : d.Optimal S) :
    IsLUB (rates d) (G d) ∧ G d / S ≤ 3 := by
  have h := nonempty_rates d
  exact ⟨isLUB_csSup h ⟨3*S,cap n s⟩,(div_le_iff₀ s.1).mpr (csSup_le h (cap n s))⟩

def gains : Set ℝ := {x | ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (d : Table ι) (S : ℝ), d.N = 3 ∧ d.Optimal S ∧ x = G d / S}

def C₃ : ℝ := sSup gains

local instance : Fintype Material := ⟨{A,B,C},by intro m; cases m <;> simp⟩
local instance : Nonempty Material := ⟨A⟩

theorem close (ε : ℝ) (h : 0 < ε) :
    ∃ x ∈ gains, 3-ε < x := by
  obtain ⟨d,S,f,r,n,_,s,_,_,w,b,_⟩ := witness ε h
  have u := (graph_bounds n s).1.1 (show ratio f r ∈ rates d from ⟨f,r,w,rfl⟩)
  exact ⟨G d / S,⟨Material,inferInstance,inferInstance,d,S,n,s,rfl⟩,
    b.trans_le (div_le_div_of_nonneg_right u s.1.le)⟩

theorem sharp_three : IsLUB gains 3 := by
  constructor
  · rintro _ ⟨α,fin,inh,d,S,n,s,rfl⟩
    exact (graph_bounds n s).2
  · intro b hb
    by_contra! h
    obtain ⟨x,hx,k⟩ := close (3-b) (sub_pos.mpr h)
    linarith only [hb hx,k]

theorem value : C₃ = 3 := by
  obtain ⟨x,hx,_⟩ := close 1 zero_lt_one
  exact (isLUB_csSup (show gains.Nonempty from ⟨x,hx⟩) ⟨3,sharp_three.1⟩).unique sharp_three

end
end Diode.Three
