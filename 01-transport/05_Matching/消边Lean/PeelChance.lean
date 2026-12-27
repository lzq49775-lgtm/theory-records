import PeelCore

/-! Rational finite laws. No independence of earlier selection events is required. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]

structure Law (E : Type) where
  Ω : Type
  support : Finset Ω
  wt : Ω → ℚ
  pick : Ω → Finset E

def Matching (G : Model E V) (s : Finset E) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → Disjoint (G.pts e) (G.pts f)

def Law.mass (L : Law E) (e : E) : ℚ :=
  ∑ i ∈ L.support, if e ∈ L.pick i then L.wt i else 0

def Law.free (L : Law E) (N : Finset E) : ℚ :=
  ∑ i ∈ L.support, if Disjoint (L.pick i) N then L.wt i else 0

structure Assigned (G : Model E V) (s : Finset E) (L : Law E) : Prop where
  pos : ∀ i ∈ L.support, 0 ≤ L.wt i
  total : ∑ i ∈ L.support, L.wt i = 1
  sub : ∀ i ∈ L.support, L.pick i ⊆ s
  match_ok : ∀ i ∈ L.support, Matching G (L.pick i)
  half : ∀ e ∈ s, L.mass e = G.z e / 2

def HasHalf (G : Model E V) (s : Finset E) := ∃ L, Assigned G s L

variable {G : Model E V} {s t : Finset E} {L : Law E} {e : E}

omit [DecidableEq V] in
theorem Assigned.le_half (h : Assigned G t L) (e : E) : L.mass e ≤ G.z e / 2 := by
  by_cases he : e ∈ t
  · exact (h.half e he).le
  have hem : L.mass e = 0 := by
    refine sum_eq_zero fun i hi => if_neg ?_
    exact fun hh => he (h.sub i hi hh)
  rw [hem]
  exact div_nonneg (G.pos e) (by norm_num)

/- A missing edge cannot itself block its insertion. -/
omit [DecidableEq V] in
theorem Assigned.union_bound (h : Assigned G t L) (hne : e ∉ t) (N : Finset E) :
    1 ≤ L.free N + ∑ f ∈ N.erase e, L.mass f := by
  unfold Law.free Law.mass
  rw [sum_comm (s := N.erase e), ← sum_add_distrib, ← h.total]
  refine sum_le_sum fun i hi => ?_
  have hp (f : E) (_ : f ∈ N.erase e) :
      0 ≤ if f ∈ L.pick i then L.wt i else 0 := by
    split
    · exact h.pos i hi
    · exact le_rfl
  by_cases hd : Disjoint (L.pick i) N
  · rw [if_pos hd]
    exact le_add_of_nonneg_right (sum_nonneg hp)
  rw [if_neg hd,zero_add]
  obtain ⟨f,hf,hN⟩ := not_disjoint_iff.mp hd
  have hne' : f ≠ e := fun hfe => hne (hfe ▸ h.sub i hi hf)
  have hb := single_le_sum hp (mem_erase.mpr ⟨hne',hN⟩)
  simpa only [if_pos hf] using hb

theorem Assigned.available (h : Assigned G t L) (he : e ∈ s) (hne : e ∉ t)
    (hm : ∑ f ∈ hood G s e, G.z f ≤ 2) : G.z e / 2 ≤ L.free (hood G s e) := by
  have hu := h.union_bound hne (hood G s e)
  have hb : (∑ f ∈ (hood G s e).erase e, L.mass f) ≤
      (∑ f ∈ (hood G s e).erase e, G.z f) / 2 := by
    rw [div_eq_mul_inv, sum_mul]
    exact sum_le_sum fun f _ => by simpa only [div_eq_mul_inv] using h.le_half f
  linarith [sum_erase_add (hood G s e) G.z (mem_self G he)]

theorem coin {x a : ℚ} (hx : 0 ≤ x) (ha : x ≤ a) :
    ∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 ∧ p * a = x := by
  by_cases h : a = 0
  · exact ⟨0,le_rfl,by norm_num,by linarith⟩
  have hp := lt_of_le_of_ne (hx.trans ha) (Ne.symm h)
  exact ⟨x/a,div_nonneg hx hp.le,(div_le_iff₀ hp).mpr (by simpa only [one_mul] using ha),div_mul_cancel₀ _ h⟩

/- In the success branch add e only when its entire conflict neighborhood is free. -/
def Law.toss (L : Law E) (e : E) (N : Finset E) (p : ℚ) : Law E where
  Ω := L.Ω ⊕ L.Ω
  support := L.support.disjSum L.support
  wt := Sum.elim (fun i => (1-p) * L.wt i) (fun i => p * L.wt i)
  pick := Sum.elim L.pick (fun i => if Disjoint (L.pick i) N then insert e (L.pick i) else L.pick i)

omit [DecidableEq V] in
theorem toss_total (h : Assigned G t L) (e : E) (N : Finset E) (p : ℚ) :
    ∑ i ∈ (L.toss e N p).support, (L.toss e N p).wt i = 1 := by
  simp only [Law.toss, sum_disj_sum, Sum.elim_inl, Sum.elim_inr, ← mul_sum,h.total]
  ring

theorem toss_old (L : Law E) (N : Finset E) (p : ℚ) {f : E} (hne : f ≠ e) :
    (L.toss e N p).mass f = L.mass f := by
  simp only [Law.mass, Law.toss, sum_disj_sum, Sum.elim_inl, Sum.elim_inr]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Disjoint (L.pick i) N <;> by_cases hf : f ∈ L.pick i <;>
    simp [h,hf,hne] <;> ring

omit [DecidableEq V] in
theorem toss_new (h : Assigned G t L) (N : Finset E) (p : ℚ) (hne : e ∉ t) :
    (L.toss e N p).mass e = p * L.free N := by
  simp only [Law.free, Law.mass, Law.toss, sum_disj_sum, Sum.elim_inl, Sum.elim_inr]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : e ∉ L.pick i := fun hh => hne (h.sub i hi hh)
  by_cases hd : Disjoint (L.pick i) N <;> simp [hd,hi']

end Peel
