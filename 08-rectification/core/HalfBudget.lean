import Deficit

namespace Diode.Bands
noncomputable section

namespace Pattern
variable (s : Pattern) {V : Type} {u v : V → ℝ} {a b : V}
variable {es : List (Rod Bool V)} {f r : ℝ}

private theorem localTotal (net : s.table.State a b u v es f r) (k : Rod Bool V)
    (hk : k ∈ es) :
    let pot := fun i => s.phi (rank u es (u i)) (u i) (v i)
    (s.table.K k.m (u k.b)-s.table.K k.m (u k.a))*(pot k.b-pot k.a) ≤
      s.loss k.m (u k.a) (v k.a) (u k.b) (v k.b) := by
  dsimp only
  obtain ⟨l,t,p,q⟩ := net.within k.a
  obtain ⟨L,T,P,Q⟩ := net.within k.b
  rcases lt_trichotomy (u k.a) (u k.b) with o|o|o
  · have z := rank_lt (u:=u) hk (o.trans_le (le_max_right _ _)) (max_le o.le le_rfl)
    exact s.penalise k.m z l o.le T p q P Q
  · have h : 0 ≤ s.loss k.m (u k.a) (v k.a) (u k.b) (v k.b) := by
      simpa using s.lossSquare k.m 0 l o.le T p q P Q
    rw [o] at h ⊢
    simpa using h
  have z := rank_lt (u:=u) hk (o.trans_le (le_max_left _ _)) (max_le le_rfl o.le)
  rw [s.lossFlip]
  linarith only [s.penalise k.m z L o.le t P Q p q]

theorem deficitForward {k : ℕ} (net : s.table.State a b u v es f r) (hf : 0 < f)
    (small : es.length+k ≤ 2*s.n) :
    f ≤ s.cap k*r := by
  let pot := fun i => s.phi (rank u es (u i)) (u i) (v i)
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
      have j := mul_le_mul_of_nonneg_left (s.localTotal net k hk) (net.positive k hk).le
      have p := ih (fun i t => h i (List.mem_cons_of_mem _ t))
      rw [Table.form,Table.form]
      dsimp only [F,G,pot,loss] at j p ⊢
      linarith only [p,j]
  have z := t es (fun _ h => h)
  have left : pot a=0 := by unfold pot;rw [net.data.1,net.data.2.2.1,s.startPhi]
  have right : s.fee k ≤ pot b := by
    unfold pot
    rw [net.data.2.1,net.data.2.2.2]
    exact s.endPhi ((Nat.add_le_add_right (rank_le u es _) k).trans small)
  rw [net.forward,net.reverse] at z
  dsimp only [F,G] at z
  rw [left,net.data.1,net.data.2.1,net.data.2.2.1,net.data.2.2.2] at z
  have m : s.upper s.table.L-s.upper 0=s.M := rfl
  unfold cap
  rw [div_mul_eq_mul_div,le_div_iff₀ (add_pos_of_pos_of_nonneg s.Mp (s.feeNN k))]
  linarith only [z,mul_le_mul_of_nonneg_left right hf.le,congrArg (fun z => f*z) m,
    congrArg (fun z => f*z) s.meet,congrArg (fun z => r*s.R*z) s.meet]

/-- Arbitrary finite networks with k or more missing rods. -/
theorem missing {p k : ℕ} (net : s.table.Built p f r) (small : p+k ≤ 2*s.n) :
    ratio f r ≤ s.cap k := by
  obtain ⟨hf,hr,V,a,b,u,v,l,e,w⟩ := net
  have weak : l.length+k ≤ 2*s.n := by omega
  exact ratio_le hf hr (s.deficitForward w hf weak) (s.deficitForward w.swap hr weak)

end Pattern

def halfFamily (n : ℕ) (h : 0 < n) : Pattern := ⟨5/2,2,n,by norm_num,by norm_num,h⟩

theorem familyCost (n : ℕ) (h : 0 < n) {k : ℕ} (q : k ≤ n) :
    (halfFamily n h).cap k = (10:ℝ)*n/(4*n+k) := by
  let s := halfFamily n h
  have pos : (0:ℝ) < n := by exact_mod_cast h
  have pn : s.per=6 := by
    norm_num [s,halfFamily,Pattern.per,Pattern.miss,Pattern.leanDrop,Pattern.half,
      Pattern.p,Pattern.amp,min_def]
  have mm : s.M=24*(n:ℝ) := by
    rw [s.Mform]
    simp only [s,halfFamily,Pattern.amp,Pattern.A,Pattern.X,Pattern.p]
    ring
  have b : s.H^2/s.A=(25/4:ℝ)*n := by
    simp only [s,halfFamily,Pattern.H,Pattern.A,Pattern.X,Pattern.p]
    field_simp;ring
  have le : (k:ℝ) ≤ n := by exact_mod_cast q
  change s.cap k = _
  rw [Pattern.cap,Pattern.fee,pn,mm,b,min_eq_right (by linarith only [pos,le])]
  change ((5/2:ℝ)*(24*n))/(24*n+6*k)=(10:ℝ)*n/(4*n+k)
  field_simp
  ring

theorem halfCost (n : ℕ) (h : 0 < n) : (halfFamily n h).cap n = 2 := by
  rw [familyCost n h le_rfl]
  have pos : (0:ℝ) < n := by exact_mod_cast h
  field_simp
  ring

/-- With the same three possible conductivity levels at every size, halving
the number of physical rods loses at least 20 percent of the global optimum. -/
theorem half_budget (n : ℕ) (h : 0 < n) :
    let d := (halfFamily n h).table
    d.N=n+1 ∧ (∀ m j, d.k m j=1 ∨ d.k m j=1/5 ∨ d.k m j=5) ∧
    d.Optimal (5/2) ∧ d.Built (2*n) (5/2) 1 ∧
    ∀ (p : ℕ) (f r : ℝ), d.Built p f r →
      ratio f r ≤ 5/2 ∧ (p ≤ n → ratio f r ≤ 2) := by
  let s := halfFamily n h
  refine ⟨rfl,?_,s.optimal,s.chain.built,fun p f r net => ⟨(s.threshold net).1,fun a => ?_⟩⟩
  · intro m j
    simp only [halfFamily,Pattern.table,Pattern.amp]
    split_ifs <;> norm_num
  have q : p+n ≤ 2*s.n := by change p+n ≤ 2*n;omega
  exact (s.missing net q).trans_eq (halfCost n h)

/-- Over the entire upper half of the budget interval, the penalty is
at least k/(4*n+k) relative to the full optimum. -/
theorem budget_curve (n : ℕ) (h : 0 < n) {p k : ℕ} {f r : ℝ}
    (d : (halfFamily n h).table.Built p f r) (hk : k ≤ n) (l : p+k ≤ 2*n) :
    ratio f r ≤ (10:ℝ)*n/(4*n+k) :=
  ((halfFamily n h).missing d l).trans_eq (familyCost n h hk)

/-- A 95 percent design must retain at least 17/19 of the full 2n rods. -/
theorem near_full (n : ℕ) (h : 0 < n) {p : ℕ} {f r : ℝ}
    (d : (halfFamily n h).table.Built p f r)
    (t : 19/20*(5/2) ≤ ratio f r) : 34*n ≤ 19*p := by
  rcases le_or_gt p n with a|a
  · have u := ((half_budget n h).2.2.2.2 p f r d).2 a
    linarith only [t,u]
  rcases le_or_gt (2*n) p with b|b
  · omega
  let k := 2*n-p
  have bound := t.trans (budget_curve n h (k:=k) d (by unfold k;omega) (by unfold k;omega))
  have pos : (0:ℝ) < n := by exact_mod_cast h
  have low : 19*(k:ℝ) ≤ 4*(n:ℝ) := by
    have u := (le_div_iff₀ (by positivity : (0:ℝ) < 4*n+k)).mp bound
    linarith only [u]
  have y : 19*k ≤ 4*n := by exact_mod_cast low
  unfold k at y
  omega

end
end Diode.Bands
