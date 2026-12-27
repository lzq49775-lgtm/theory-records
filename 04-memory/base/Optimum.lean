import Theorems
import TimeRoot
import Peak
import Window

/-! The exact band-limited optimization theorem. T is chosen from the rates
alone. Both the optimal history and the two-rate law exist before a
competitor's number of modes, weights, rates, history or time is chosen. -/

namespace SpectralMemory

open Set

/-- The extremal two-rate example crosses exactly once, even though
competing histories have no constraint on how many times they cross. -/
theorem single_crossing {l u w T : ℝ} {q : Bool → ℝ}
    (hl : 0 < l) (hu : l < u) (hw : 0 ≤ w) (ht : 0 < T)
    (hq : ∀ i, 0 < q i) (hb : 0 < 1-2*Real.exp (-u*w))
    (hi : 0 < gap q (endpoints l u) (switched w) 0)
    (hf : gap q (endpoints l u) (switched w) T < 0) :
    ∃! s : ℝ, 0 < s ∧ gap q (endpoints l u) (switched w) s = 0 := by
  have hr : ∀ i, 0 < endpoints l u i := by
    intro i
    cases i
    · exact hl.trans hu
    · exact hl
  let a := q true * (1-2*Real.exp (-l*w))
  let b := q false * (1-2*Real.exp (-u*w))
  let f := fun s : ℝ => a + b * Real.exp ((l-u)*s)
  have eq (s : ℝ) (hs : 0 ≤ s) :
      gap q (endpoints l u) (switched w) s = Real.exp (-l*s) * f s := by
    rw [switched_gap q hr hw hs, swapGap_modes, Fintype.sum_bool]
    have fac : Real.exp (-u*s) = Real.exp (-l*s)*Real.exp ((l-u)*s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [endpoints, Bool.false_eq_true, if_false, if_true, fac, f, a, b]
    ring
  have hm : StrictAnti f := by
    intro x y hxy
    exact add_lt_add_left (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (sub_neg.mpr hu)))
      (mul_pos (hq false) hb)) a
  have hc : Continuous f := continuous_const.add (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  rw [eq 0 le_rfl, mul_zero, Real.exp_zero, one_mul] at hi
  rw [eq T ht.le] at hf
  have hneg : f T < 0 := neg_of_mul_neg_right hf (Real.exp_pos _).le
  obtain ⟨s,hs,hfs⟩ := intermediate_value_Icc' ht.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f T) (f 0) from ⟨hneg.le,hi.le⟩)
  have hsp : 0 < s := hm.lt_iff_lt.mp (hfs.trans_lt hi)
  refine ⟨s,⟨hsp,by rw [eq s hs.1,hfs,mul_zero]⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  rw [eq z hz.le, mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at hz'
  exact hm.injective (hz'.trans hfs.symm)

theorem global_band_optimum {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ T > 0, l * Real.exp (-l*T) * (1 + Real.exp (-u*T)) =
          u * Real.exp (-u*T) * (1 + Real.exp (-l*T)) ∧
    ∃ w ≥ 0, 0 < 2*Real.exp (-l*w)-1 ∧ 0 < 1-2*Real.exp (-u*w) ∧
    ∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i) = 1 ∧ allowed (switched w) ∧
      0 < envelope l u w T ∧ margin q (endpoints l u) (switched w) T = envelope l u w T ∧
      (∃! s : ℝ, 0 < s ∧ gap q (endpoints l u) (switched w) s = 0) ∧
      ∀ {ι : Type} [Fintype ι] (p r : ι → ℝ) (h : ℝ → ℝ) (t : ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, l ≤ r i) → (∀ i, r i ≤ u) →
      allowed h → 0 ≤ t → margin p r h t ≤ envelope l u w T := by
  obtain ⟨T,⟨hT,he⟩,_⟩ := existsUnique_time_root hl hu
  obtain ⟨w,hw,ha,hb,hpos,hopt⟩ := exists_window hl hu hT
  obtain ⟨q,hq,hs,hi,hf⟩ := realize_envelope hl hu hw hT.le ha hb
  refine ⟨T,hT,he,w,hw,ha,hb,q,hq,hs,switched_allowed w,hpos,?_,?_,?_⟩
  · unfold margin
    rw [hi,hf,min_self]
  · exact single_crossing hl hu hw hT hq hb (hpos.trans_eq hi.symm)
      (neg_pos.mp (hpos.trans_eq hf.symm))
  intro ι inst p r h t hp hsum hlo hhi hh ht
  rcases le_or_gt (margin p r h t) 0 with hm | hm
  · exact hm.trans hpos.le
  obtain ⟨a,_,hA,hB,hbound⟩ := band_reduction hp hsum (fun i => hl.trans_le (hlo i))
    hlo hhi hh ht hm
  exact hbound.trans ((best_time hl hu he hA hB t).trans (hopt a hA hB))

#print axioms global_band_optimum
#print axioms existsUnique_time_root
#print axioms strict_third
#print axioms optimal_constant
end SpectralMemory
