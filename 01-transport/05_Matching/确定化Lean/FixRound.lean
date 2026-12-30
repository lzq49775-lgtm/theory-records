import FixPalette
import PeelChance

/-! Delete just the outputs that read an unfixed variable.
The output family needs only a downward-closed feasibility property. -/
open Finset
namespace Fixing
variable {E I A V : Type} [DecidableEq I] [DecidableEq A] [DecidableEq E]
  [Fintype I] [Fintype A] {R T r : ℕ}

def chosen (pick : (I → A) → Finset E) (e : E) (x : I → A) : ℚ :=
  if e ∈ pick x then 1 else 0

variable {p q : I → A → ℚ} {f : (I → A) → ℚ} {D : Finset I}
  {s : Finset E} {read : E → Finset I} {pick : (I → A) → Finset E}

omit [DecidableEq A] in
theorem supported (hq : Good q) : ∃ x, density q x ≠ 0 := by
  by_contra! h
  have h0 := hq.total
  simp [h] at h0

omit [DecidableEq A] [DecidableEq I] [Fintype A] in
theorem supported_bit {x : I → A} (hx : density q x ≠ 0) (i : I) : q i (x i) ≠ 0 :=
  fun h => hx (prod_eq_zero (mem_univ i) h)

omit [DecidableEq A] in
theorem fixed_avg (hq : Good q) {x : I → A} (hx : density q x ≠ 0)
    (hf : Reads f D) (hpure : ∀ i ∈ D, PureAt q i) : avg q f = f x := by
  calc
    avg q f = ∑ y, density q y * f x := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : density q y = 0
      · simp [hy]
      have he : f y = f x := by
        refine hf y x fun i hi => ?_
        obtain ⟨a,ha⟩ := hpure i hi
        exact (ha _ (supported_bit hy i)).trans (ha _ (supported_bit hx i)).symm
      rw [he]
    _ = _ := by rw [← sum_mul,hq.total,one_mul]

theorem clean_moments (hp : Good p) (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ M j ∧ ∀ e ∈ s, 0 ≤ w j e ∧ w j e ≤ M j)
    (hread : ∀ e ∈ s, Reads (chosen pick e) (read e)) (hR : ∀ e ∈ s, (read e).card ≤ R)
    (hT : ∀ i, (affected s read i).card ≤ T) (hpos : 0 < T*R) :
    ∃ x : I → A, ∃ S ⊆ s, S ⊆ pick x ∧
      ∀ j, let loss := moment p s (chosen pick) (w j) - ∑ e ∈ S, w j e
           0 ≤ loss ∧ loss ≤ ((T*R*r*T : ℕ) : ℚ) * M j := by
  obtain ⟨q,hq,hm,B,hB,hpure⟩ := all_classes hp w hread hR hT hpos
  obtain ⟨x,hx⟩ := supported hq
  let bad := B.biUnion (affected s read)
  have hbad : bad ⊆ s := by
    intro e he
    obtain ⟨_,_,ha⟩ := mem_biUnion.mp he
    exact (mem_filter.mp ha).1
  have hc : bad.card ≤ T*R*r*T :=
    (card_biUnion_le_card_mul B _ T (fun i _ => hT i)).trans (Nat.mul_le_mul_right _ hB)
  have hgood (e : E) (he : e ∈ s \ bad) : avg q (chosen pick e) = chosen pick e x := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    apply fixed_avg hq hx (hread e he)
    intro i hi
    exact hpure i (fun h => hn (mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨he,hi⟩⟩))
  let S := (s \ bad).filter fun e => e ∈ pick x
  refine ⟨x,S,Subset.trans (filter_subset _ _) sdiff_subset,
    fun _ he => (mem_filter.mp he).2,?_⟩
  intro j
  have heq : ∑ e ∈ S, w j e =
      ∑ e ∈ s \ bad, avg q (chosen pick e) * w j e := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    rw [hgood e he]
    simp [chosen]
  have hb (e : E) (he : e ∈ bad) :
      0 ≤ avg q (chosen pick e) * w j e ∧ avg q (chosen pick e) * w j e ≤ M j := by
    obtain ⟨h0,h1⟩ := hq.range (f := chosen pick e) (fun a => by
      unfold chosen
      split <;> norm_num)
    obtain ⟨hw0,hwM⟩ := (hw j).2 e (hbad he)
    exact ⟨mul_nonneg h0 hw0,(mul_le_of_le_one_left hw0 h1).trans hwM⟩
  have hpart := sum_sdiff (f := fun e => avg q (chosen pick e) * w j e) hbad
  dsimp only
  rw [← hm j,heq,moment,← hpart,add_sub_cancel_left]
  constructor
  · exact sum_nonneg fun e he => (hb e he).1
  have hsum := sum_le_card_nsmul bad (fun e => avg q (chosen pick e) * w j e) (M j)
    (fun e he => (hb e he).2)
  rw [nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw j).1)

/-- Specialized matching guarantee. Locality and feasibility are required for all
assignments, including assignments of zero probability under the input distribution. -/
theorem round_match {G : Peel.Model E V} (hp : Good p) (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ M j ∧ ∀ e ∈ s, 0 ≤ w j e ∧ w j e ≤ M j)
    (hread : ∀ e ∈ s, Reads (chosen pick e) (read e)) (hR : ∀ e ∈ s, (read e).card ≤ R)
    (hT : ∀ i, (affected s read i).card ≤ T) (hpos : 0 < T*R)
    (hok : ∀ x, Peel.Matching G (pick x)) :
    ∃ S ⊆ s, Peel.Matching G S ∧
      ∀ j, let loss := (∑ e ∈ s, avg p (chosen pick e) * w j e) - ∑ e ∈ S, w j e
           0 ≤ loss ∧ loss ≤ ((r*R*T^2 : ℕ) : ℚ) * M j := by
  obtain ⟨x,S,hs,hx,hl⟩ := clean_moments hp w M hw hread hR hT hpos
  refine ⟨S,hs,fun e he f hf => hok x e (hx he) f (hx hf),?_⟩
  rw [show r*R*T^2 = T*R*r*T by ring]
  exact hl

end Fixing
