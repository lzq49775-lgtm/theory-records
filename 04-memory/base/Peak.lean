import History

/-! Time optimization for the extremal value after optimizing the weights.
For each swap age the maximizing observation time is the same. -/

namespace SpectralMemory

private theorem exp_step {l u : ℝ} (hl : 0 < l) (hu : l < u) (z : ℝ) :
    u * (Real.exp (-l*z) - 1) ≤ l * (Real.exp (-u*z) - 1) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l*z))
    (Real.exp_pos (-l*z)).le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((l-u)*z))
    (Real.exp_pos (-l*z)).le
  rw [← Real.exp_add, show -l*z + l*z = 0 by ring, Real.exp_zero] at h₁
  rw [← Real.exp_add, show -l*z + (l-u)*z = -u*z by ring] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu.le),
                 mul_le_mul_of_nonneg_left h₂ hl.le]

theorem best_ratio {l u T : ℝ} (hl : 0 < l) (hu : l < u)
    (hT : l * Real.exp (-l*T) * (1+Real.exp (-u*T)) =
          u * Real.exp (-u*T) * (1+Real.exp (-l*T))) (t : ℝ) :
    (1+Real.exp (-u*T))*(1+Real.exp (-l*t)) ≤
      (1+Real.exp (-u*t))*(1+Real.exp (-l*T)) := by
  have h := mul_le_mul_of_nonneg_left (exp_step hl hu (t-T))
    (mul_nonneg (Real.exp_pos (-u*T)).le (add_nonneg zero_le_one (Real.exp_pos (-l*T)).le))
  have H := congrArg (fun a => a * (Real.exp (-l*(t-T)) - 1)) hT
  have factor (a : ℝ) : Real.exp (-a*t) = Real.exp (-a*T) * Real.exp (-a*(t-T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [factor l, factor u]
  dsimp only at H
  apply le_of_mul_le_mul_left _ hl
  linarith only [h,H]

private theorem bound_order {A B x y X Y : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : 0 < x) (hy : 0 < y) (hX : 0 < X) (hY : 0 < Y)
    (hr : (1+Y)*(1+x) ≤ (1+y)*(1+X)) : bound A B x y ≤ bound A B X Y := by
  have D := add_pos (mul_pos ha (add_pos one_pos hx)) (mul_pos hb (add_pos one_pos hy))
  have D' := add_pos (mul_pos ha (add_pos one_pos hX)) (mul_pos hb (add_pos one_pos hY))
  apply (div_le_div_iff₀ D D').mpr
  linarith only [mul_le_mul_of_nonneg_left hr (mul_pos (mul_pos ha hb) (add_pos ha hb)).le]

/-- For each admissible w the same T maximizes the envelope.
The formula concerns the envelope over spectra, not one fixed system. -/
theorem best_time {l u T w : ℝ} (hl : 0 < l) (hu : l < u)
    (hT : l * Real.exp (-l*T) * (1+Real.exp (-u*T)) =
          u * Real.exp (-u*T) * (1+Real.exp (-l*T)))
    (ha : 0 < 2*Real.exp (-l*w)-1) (hb : 0 < 1-2*Real.exp (-u*w))
    (t : ℝ) : envelope l u w t ≤ envelope l u w T :=
  bound_order ha hb (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (best_ratio hl hu hT t)

#print axioms best_time
end SpectralMemory
