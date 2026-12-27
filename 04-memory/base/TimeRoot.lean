import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniqueness of the positive critical time for the two-rate envelope. -/

open Filter Set
open scoped Topology

namespace SpectralMemory

noncomputable def timeAux (l u T : ℝ) : ℝ :=
  u * Real.exp ((l-u)*T) + (u-l) * Real.exp (-u*T)

theorem strictAnti_timeAux {l u : ℝ} (hl : 0 < l) (hlu : l < u) :
    StrictAnti (timeAux l u) := by
  have hu := hl.trans hlu
  intro x y hxy
  exact add_lt_add
    (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (sub_neg.mpr hlu))) hu)
    (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hu)))
      (sub_pos.mpr hlu))

theorem time_factor (l u T : ℝ) :
    l * Real.exp (-l*T) * (1 + Real.exp (-u*T)) -
    u * Real.exp (-u*T) * (1 + Real.exp (-l*T)) =
      Real.exp (-l*T) * (l - timeAux l u T) := by
  have h : Real.exp (-l*T) * Real.exp ((l-u)*T) = Real.exp (-u*T) := by
    rw [← Real.exp_add, show -l*T + (l-u)*T = -u*T by ring]
  unfold timeAux
  linarith only [congrArg (fun z : ℝ => u*z) h]

theorem time_root_iff (l u T : ℝ) :
    l * Real.exp (-l*T) * (1 + Real.exp (-u*T)) =
    u * Real.exp (-u*T) * (1 + Real.exp (-l*T)) ↔ timeAux l u T = l := by
  rw [← sub_eq_zero, time_factor, mul_eq_zero, or_iff_right (Real.exp_pos _).ne',
    sub_eq_zero, eq_comm]

/-- The optimal observation equation has exactly one positive solution
for any distinct, strictly positive endpoints. -/
theorem existsUnique_time_root {l u : ℝ} (hl : 0 < l) (hlu : l < u) :
    ∃! T : ℝ, 0 < T ∧ l * Real.exp (-l*T) * (1 + Real.exp (-u*T)) =
      u * Real.exp (-u*T) * (1 + Real.exp (-l*T)) := by
  have hu := hl.trans hlu
  have he {a : ℝ} (ha : a < 0) :
      Tendsto (fun t : ℝ => Real.exp (a*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  have hlim : Tendsto (timeAux l u) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((he (sub_neg.mpr hlu)).const_mul u).add ((he (neg_neg_of_pos hu)).const_mul (u-l))
  have h0 : l < timeAux l u 0 := by
    simp only [timeAux, mul_zero, Real.exp_zero, mul_one]
    linarith
  have hc : Continuous (timeAux l u) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  obtain ⟨b, hb, hb'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hl))).exists
  obtain ⟨T, hT, heq⟩ := intermediate_value_Icc' hb hc.continuousOn
    (show l ∈ Icc (timeAux l u b) (timeAux l u 0) from ⟨le_of_lt hb', h0.le⟩)
  have hpos : 0 < T := lt_of_le_of_ne hT.1 (by
    intro h
    rw [← h] at heq
    exact h0.ne heq.symm)
  refine ⟨T, ⟨hpos, (time_root_iff l u T).mpr heq⟩, ?_⟩
  intro t ht
  exact (strictAnti_timeAux hl hlu).injective (((time_root_iff l u t).mp ht.2).trans heq.symm)

#print axioms existsUnique_time_root

end SpectralMemory
