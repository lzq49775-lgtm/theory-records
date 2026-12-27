import FloorShare

/-!
Shape facts for prescribed-outlet comparisons. The quotient I/E is a
secant of L from the fixed endpoint 0, with the derivative at coincidence.
-/
noncomputable section
namespace Outlet.Extreme
open Adjust Real Set

theorem fixed_I_anti : StrictAnti (fun t : ℝ => I t / E t) := by
  have hz : I 0 / E 0 = gain 0 := by norm_num [E, I_zero, gain_zero]
  have hs (t : ℝ) (ht : t ≠ 0) : I t / E t = slope L 0 (-t) := by
    rw [slope_def_field, L_zero, sub_zero, L, neg_neg,
      div_eq_div_iff (E_pos _).ne' (neg_ne_zero.mpr ht), sub_mul,
      div_mul_cancel₀ _ (E_pos t).ne', one_mul]
    linarith only [E_I t]
  intro a b h
  change I b / E b < I a / E a
  by_cases ha : a = 0
  · subst a
    rw [hs b h.ne', hz, slope_comm]
    exact residual_convex.slope_lt_of_hasDerivAt (mem_univ _) (mem_univ _)
      (neg_lt_zero.mpr h) (L_diff 0)
  by_cases hb : b = 0
  · subst b
    rw [hz, hs a ha]
    exact residual_convex.lt_slope_of_hasDerivAt (mem_univ _) (mem_univ _)
      (neg_pos.mpr h) (L_diff 0)
  rw [hs b hb, hs a ha, slope_def_field, slope_def_field]
  exact residual_convex.secant_strict_mono (mem_univ _) (mem_univ _) (mem_univ _)
    (neg_ne_zero.mpr hb) (neg_ne_zero.mpr ha) (neg_lt_neg h)

theorem fixed_I_convex : StrictConvexOn ℝ univ I := by
  have hm : StrictMono (integralM 1) :=
    strictMono_of_hasDerivAt_pos (integralM_deriv 1) (integralM_pos 2)
  have hd : deriv I = integralM 1 := funext fun t => (integralM_deriv 0 t).deriv
  have h : StrictMono (deriv I) := hd.symm ▸ hm
  exact h.strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun t => (integralM_deriv 0 t).continuousAt)

theorem fixed_gain_ratio (t : ℝ) : gain t / L t = I t / E t := by
  have he : L t * E t = exp t := by
    rw [L_balance, add_mul, div_mul_cancel₀ _ (E_pos t).ne', E_equation, sub_add_cancel]
  have h : (I t + I (-t)) * L t = E t := by
    apply mul_right_cancel₀ (E_pos t).ne'
    rw [mul_assoc, he, mul_comm, ← E_square, sq]
  rw [gain, div_div, h]

end Outlet.Extreme
