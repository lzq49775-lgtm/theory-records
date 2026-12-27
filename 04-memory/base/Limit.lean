import Envelope
import Mathlib.Tactic.NormNum

/-! Sharpness in the unrestricted rate band. Both times are fixed at one,
while the two positive rates approach zero and infinity respectively. -/

open Filter
open scoped Topology

namespace SpectralMemory

/-- The endpoints remain admissible along the limiting family. -/
theorem third_limits :
    Tendsto (fun n : ℝ =>
      bound (2 * Real.exp (-(n⁻¹) * 1) - 1) (1 - 2 * Real.exp (-n * 1))
        (Real.exp (-(n⁻¹) * 1)) (Real.exp (-n * 1))) atTop (𝓝 (1 / 3)) ∧
    (∀ᶠ n : ℝ in atTop, 0 < n⁻¹ ∧ n⁻¹ < n ∧
      0 < 2 * Real.exp (-(n⁻¹) * 1) - 1 ∧ 0 < 1 - 2 * Real.exp (-n * 1)) := by
  have hi : Tendsto (fun n : ℝ => n⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hx : Tendsto (fun n : ℝ => Real.exp (-(n⁻¹) * 1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, Real.exp_zero, mul_one] using
      Real.continuous_exp.continuousAt.tendsto.comp hi.neg
  have hy : Tendsto (fun n : ℝ => Real.exp (-n * 1)) atTop (𝓝 0) := by
    simpa only [mul_one] using Real.tendsto_exp_neg_atTop_nhds_zero
  have ha : Tendsto (fun n : ℝ => 2 * Real.exp (-(n⁻¹) * 1) - 1) atTop (𝓝 1) := by
    convert (hx.const_mul 2).sub_const 1 using 2
    norm_num
  have hb : Tendsto (fun n : ℝ => 1 - 2 * Real.exp (-n * 1)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (hy.const_mul 2).const_sub 1
  constructor
  · have num := (ha.mul hb).mul (hx.sub hy)
    have den := (ha.mul (hx.const_add 1)).add (hb.mul (hy.const_add 1))
    unfold bound
    convert num.div den (by norm_num) using 2
    norm_num
  · filter_upwards [eventually_gt_atTop (1 : ℝ), ha.eventually (lt_mem_nhds zero_lt_one),
      hb.eventually (lt_mem_nhds zero_lt_one)] with n hn ha' hb'
    exact ⟨inv_pos.mpr (zero_lt_one.trans hn), (inv_lt_one_of_one_lt₀ hn).trans hn, ha', hb'⟩

/-- Every proposed upper bound below one third fails for a finite two-mode band. -/
theorem approach_third {b : ℝ} (hb : b < 1 / 3) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ 0 < 2 * Real.exp (-l * 1) - 1 ∧
      0 < 1 - 2 * Real.exp (-u * 1) ∧
      b < bound (2 * Real.exp (-l * 1) - 1) (1 - 2 * Real.exp (-u * 1))
        (Real.exp (-l * 1)) (Real.exp (-u * 1)) := by
  obtain ⟨n, ⟨hl, hlu, hA, hB⟩, h⟩ :=
    (third_limits.2.and (third_limits.1.eventually (lt_mem_nhds hb))).exists
  exact ⟨n⁻¹, n, hl, hlu, hA, hB, h⟩

#print axioms third_limits
#print axioms approach_third

end SpectralMemory
