import Shortfall

/-! A uniform strict performance gap below the sharp rod count.
It allows arbitrary positive geometry multipliers and any wiring. -/
namespace Diode.Bands
noncomputable section

namespace Pattern
variable (s : Pattern) {V : Type} {u v : V → ℝ} {a b : V}
variable {es : List (Rod Bool V)} {f r : ℝ}

private theorem localLoss (net : s.table.State a b u v es f r) (k : Rod Bool V)
    (hk : k ∈ es) :
    let pot := fun i => s.potential (rank u es (u i)) (u i) (v i)
    (s.table.K k.m (u k.b)-s.table.K k.m (u k.a))*(pot k.b-pot k.a) ≤
      s.loss k.m (u k.a) (v k.a) (u k.b) (v k.b) := by
  dsimp only
  obtain ⟨l,t,p,q⟩ := net.within k.a
  obtain ⟨L,T,P,Q⟩ := net.within k.b
  rcases lt_trichotomy (u k.a) (u k.b) with o|o|o
  · have z := rank_lt (u:=u) hk (o.trans_le (le_max_right _ _)) (max_le o.le le_rfl)
    exact s.corrected k.m z l o.le T p q P Q
  · have h : 0 ≤ s.loss k.m (u k.a) (v k.a) (u k.b) (v k.b) := by
      simpa using s.lossSquare k.m 0 l o.le T p q P Q
    rw [o] at h ⊢
    simpa using h
  have z := rank_lt (u:=u) hk (o.trans_le (le_max_left _ _)) (max_le le_rfl o.le)
  rw [s.lossFlip]
  linarith only [s.corrected k.m z L o.le t P Q p q]

theorem fewerForward (net : s.table.State a b u v es f r) (small : es.length < 2*s.n) :
    f ≤ s.limit*r := by
  let pot := fun i => s.potential (rank u es (u i)) (u i) (v i)
  let F := fun i => s.upper (u i)+2*s.R*s.lower (v i)-pot i
  let G := fun i => s.R^2*s.lower (v i)
  have t : ∀ l : List (Rod Bool V), (∀ k ∈ l, k ∈ es) →
      0 ≤ s.table.form u F l+s.table.form v G l := by
    intro l
    induction l with
    | nil => simp [Table.form]
    | cons k l ih =>
      intro h
      have hk := h k (List.mem_cons_self ..)
      have j := mul_le_mul_of_nonneg_left (s.localLoss net k hk) (net.positive k hk).le
      have p := ih (fun i t => h i (List.mem_cons_of_mem _ t))
      rw [Table.form,Table.form]
      dsimp only [F,G,pot,loss] at j p ⊢
      linarith only [p,j]
  have z := t es (fun _ h => h)
  have left : pot a=0 := by unfold pot;rw [net.data.1,net.data.2.2.1,s.initial]
  have right : pot b=s.charge := by
    unfold pot
    rw [net.data.2.1,net.data.2.2.2]
    exact s.terminal ((rank_le u es _).trans_lt small)
  rw [net.forward,net.reverse] at z
  dsimp only [F,G] at z
  rw [left,right,net.data.1,net.data.2.1,net.data.2.2.1,net.data.2.2.2] at z
  have m : s.upper s.table.L-s.upper 0=s.M := rfl
  unfold limit
  rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos s.Mp s.pay)]
  linarith only [z,congrArg (fun z => f*z) m,congrArg (fun z => f*z) s.meet,
    congrArg (fun z => r*s.R*z) s.meet]

theorem fewer (net : s.table.State a b u v es f r) (small : es.length < 2*s.n)
    (hf : 0 < f) (hr : 0 < r) : ratio f r ≤ s.limit :=
  ratio_le hf hr (s.fewerForward net small) (s.fewerForward net.swap small)

theorem threshold {p : ℕ} (net : s.table.Built p f r) :
    ratio f r ≤ s.R ∧ (p < 2*s.n → ratio f r ≤ s.limit) := by
  obtain ⟨hf,hr,V,a,b,u,v,l,e,w⟩ := net
  exact ⟨(s.unrestricted w hf hr).1,fun h => s.fewer w (e.trans_lt h) hf hr⟩

end Pattern

/-- A quantitative separation in one common finite-list model. -/
theorem sharp_budget (n : ℕ) (hn : 0 < n) (R c : ℝ) (h : 1 < R) (t : 1 < c) :
    ∃ (d : Table Bool) (B : ℝ), d.N=n+1 ∧
      (∀ m j, 1/(R*c) ≤ d.k m j ∧ d.k m j ≤ R*c) ∧
      d.Optimal R ∧ d.Built (2*n) R 1 ∧ B<R ∧
      ∀ (p : ℕ) (f r : ℝ), d.Built p f r →
        ratio f r ≤ R ∧ (p < 2*n → ratio f r ≤ B) := by
  let s : Pattern := ⟨R,c,n,h,t,hn⟩
  exact ⟨s.table,s.limit,rfl,s.bounds,s.optimal,s.chain.built,s.below,fun _ _ _ => s.threshold⟩

def four : Pattern := ⟨8/3,3/2,3,by norm_num,by norm_num,by decide⟩

theorem five_rods :
    four.table.N=4 ∧ four.table.Built 6 (8/3) 1 ∧ four.table.Optimal (8/3) ∧
    ∀ (p : ℕ) (f r : ℝ), four.table.Built p f r →
      ratio f r ≤ 8/3 ∧ (p ≤ 5 → ratio f r ≤ 128/53) := by
  have k : four.limit=128/53 := by
    rw [Pattern.limit,four.Mform]
    norm_num [Pattern.charge,Pattern.H,Pattern.A,Pattern.X,Pattern.amp,
      Pattern.leanDrop,Pattern.miss,Pattern.half,Pattern.p,four,min_def]
  refine ⟨rfl,four.chain.built,four.optimal,?_⟩
  intro p f r net
  have w := four.threshold net
  exact ⟨w.1,fun h => (w.2 (show p < 2*3 by omega)).trans_eq k⟩

end
end Diode.Bands

