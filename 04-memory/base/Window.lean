import History
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-! Attainment of the envelope maximum in the admissible waiting interval. -/

open Set

namespace SpectralMemory

private theorem exp_half_at {r : ℝ} (hr : 0 < r) :
    2 * Real.exp (-r * (Real.log 2 / r)) = 1 := by
  rw [neg_mul, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log two_pos,
    mul_inv_cancel₀ two_pos.ne']

/-- For any positive observation time the envelope has a positive maximum
strictly between the half-lives of the two endpoint rates. -/
theorem exists_window {l u T : ℝ} (hl : 0 < l) (hu : l < u) (ht : 0 < T) :
    ∃ w ≥ 0, 0 < 2*Real.exp (-l*w)-1 ∧ 0 < 1-2*Real.exp (-u*w) ∧
      0 < envelope l u w T ∧ ∀ a : ℝ, 0 < 2*Real.exp (-l*a)-1 →
        0 < 1-2*Real.exp (-u*a) → envelope l u a T ≤ envelope l u w T := by
  let L := Real.log 2 / u
  let R := Real.log 2 / l
  let A := fun w : ℝ => 2*Real.exp (-l*w)-1
  let B := fun w : ℝ => 1-2*Real.exp (-u*w)
  let x := Real.exp (-l*T)
  let y := Real.exp (-u*T)
  have hu0 := hl.trans hu
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLR : L < R := div_lt_div_of_pos_left hlog hl hu
  have hA : StrictAnti A := by
    intro a b hab
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_neg_of_pos hl))) two_pos) 1
  have hB : StrictMono B := by
    intro a b hab
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_neg_of_pos hu0))) two_pos) 1
  have hAR : A R = 0 := sub_eq_zero.mpr (exp_half_at hl)
  have hBL : B L = 0 := sub_eq_zero.mpr (exp_half_at hu0).symm
  have hx : 0 < 1+x := add_pos one_pos (Real.exp_pos _)
  have hy : 0 < 1+y := add_pos one_pos (Real.exp_pos _)
  have hxy : 0 < x-y := sub_pos.mpr (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right (neg_lt_neg hu) ht))
  have hD (w : ℝ) (hw : w ∈ Icc L R) : 0 < A w*(1+x) + B w*(1+y) := by
    rcases lt_or_eq_of_le hw.1 with hs | hs
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (hAR.symm.trans_le (hA.antitone hw.2)) hx.le)
        (mul_pos (hBL.symm.trans_lt (hB hs)) hy)
    · subst w
      rw [hBL, zero_mul, add_zero]
      exact mul_pos (hAR.symm.trans_lt (hA hLR)) hx
  have cA : Continuous A :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).sub continuous_const
  have cB : Continuous B :=
    continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  have hc : ContinuousOn (fun w => envelope l u w T) (Icc L R) :=
    ((cA.mul cB).mul (continuous_const (y := x-y))).continuousOn.div
      ((cA.mul (continuous_const (y := 1+x))).add
        (cB.mul (continuous_const (y := 1+y)))).continuousOn
      (fun w hw => (hD w hw).ne')
  obtain ⟨m, hLm, hmR⟩ := exists_between hLR
  have hm : m ∈ Icc L R := ⟨hLm.le, hmR.le⟩
  have hmid : 0 < envelope l u m T :=
    div_pos (mul_pos (mul_pos (hAR.symm.trans_lt (hA hmR))
      (hBL.symm.trans_lt (hB hLm))) hxy) (hD m hm)
  obtain ⟨w, hw, hbest⟩ := isCompact_Icc.exists_isMaxOn ⟨m, hm⟩ hc
  have hpos : 0 < envelope l u w T := hmid.trans_le (hbest hm)
  have hwA : 0 < A w := by
    refine lt_of_le_of_ne (hAR.symm.trans_le (hA.antitone hw.2)) ?_
    intro hz
    change 0 < bound (A w) (B w) x y at hpos
    simp [bound, ← hz] at hpos
  have hwB : 0 < B w := by
    refine lt_of_le_of_ne (hBL.symm.trans_le (hB.monotone hw.1)) ?_
    intro hz
    change 0 < bound (A w) (B w) x y at hpos
    simp [bound, ← hz] at hpos
  refine ⟨w, (div_pos hlog hu0).le.trans hw.1, hwA, hwB, hpos, ?_⟩
  intro a ha hb
  have hLa : L < a := hB.lt_iff_lt.mp (hBL.trans_lt hb)
  have haR : a < R := hA.lt_iff_lt.mp (hAR.trans_lt ha)
  exact hbest (show a ∈ Icc L R from ⟨hLa.le, haR.le⟩)

#print axioms exists_window

end SpectralMemory
