import PulseThermal.Half

/-! A five-observation, DC-free test. The last theorem checks a rational
box in K/W. Attribution of the empirical readings is outside Lean. -/

noncomputable section
namespace PulseThermal.Half

theorem linear_lower (μ : Law) : 2 + μ.step (1/2) ≤ 4 * μ.peak (1/2) := by
  have hpoint : ∀ x ∈ UnitSeg, 2 + (1 - x ^ (1/2 : ℝ)) ≤ 4 * kernel (1/2) x := by
    intro x hx
    have h := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hx.1 (1/2 : ℝ))
    rw [eval hx, ← mul_div_assoc, le_div_iff₀ h]
    linarith only [sq_nonneg (1 - x ^ (1/2 : ℝ))]
  have h := μ.avg_mono hpoint
  rw [Law.avg_add, Law.avg_const, Law.avg_scale] at h
  exact h

theorem linear_upper (μ : Law) :
    9 * μ.peak (1/2) ≤ 5 + 8 * μ.step (1/2) - 4 * μ.step 1 := by
  have hpoint : ∀ x ∈ UnitSeg, 9 * kernel (1/2) x ≤
      5 + 8 * (1 - x ^ (1/2 : ℝ)) - 4 * (1 - x ^ (1:ℝ)) := by
    intro x hx
    have h0 := Real.rpow_nonneg hx.1 (1/2 : ℝ)
    have h := add_pos_of_pos_of_nonneg zero_lt_one h0
    rw [eval hx, ← mul_div_assoc, div_le_iff₀ h, Real.rpow_one]
    have hs := square hx.1
    have t := mul_nonneg h0 (sq_nonneg (1 - 2 * x ^ (1/2 : ℝ)))
    linarith only [hs, congrArg (fun z => z * x ^ (1/2 : ℝ)) hs, t]
  have h := μ.avg_mono hpoint
  rw [Law.avg_scale, Law.avg_sub, Law.avg_add, Law.avg_const, Law.avg_scale, Law.avg_scale] at h
  exact h

/-- Only a common R is needed. No identity of the two spectra is used. -/
theorem cross_period (s t : Law) {R : ℝ} (hr : 0 ≤ R) :
    18 * (R*s.peak (1/2)) - 20 * (R*t.peak (1/2)) - 16 * (R*s.step (1/2)) +
      8 * (R*s.step 1) + 5 * (R*t.step (1/2)) ≤ 0 := by
  linarith only [mul_le_mul_of_nonneg_left (linear_upper s) hr,
    mul_le_mul_of_nonneg_left (linear_lower t) hr]

/-- This is a necessary lower bound on the common absolute tolerance.
The five one-sided rounded readings are independent input assumptions. -/
theorem tolerance_floor (s t : Law) {R ε : ℝ} (hr : 0 ≤ R)
    (h1 : 7.26 - ε ≤ R*s.peak (1/2))
    (h2 : R*t.peak (1/2) ≤ 4.20 + ε)
    (h3 : R*s.step (1/2) ≤ 5.74 + ε)
    (h4 : 7.07 - ε ≤ R*s.step 1)
    (h5 : 0.07 - ε ≤ R*t.step (1/2)) :
    (11.75 : ℝ) / 67 ≤ ε := by
  linarith only [cross_period s t hr, h1, h2, h3, h4, h5]

theorem box_excluded (s t : Law) {R : ℝ} (hr : 0 ≤ R)
    (h1 : 7.26 - 0.17 ≤ R*s.peak (1/2))
    (h2 : R*t.peak (1/2) ≤ 4.20 + 0.17)
    (h3 : R*s.step (1/2) ≤ 5.74 + 0.17)
    (h4 : 7.07 - 0.17 ≤ R*s.step 1)
    (h5 : 0.07 - 0.17 ≤ R*t.step (1/2)) : False := by
  have he := tolerance_floor s t hr h1 h2 h3 h4 h5
  norm_num at he

/-- Robust to any common multiplicative calibration. Here δ also absorbs
the worst individual relative discrepancy after calibration. -/
theorem relative_floor (s t : Law) {R δ g : ℝ} (hr : 0 ≤ R) (hg : 0 < g)
    (h1 : g * 7.26 * (1-δ) ≤ R*s.peak (1/2))
    (h2 : R*t.peak (1/2) ≤ g * 4.20 * (1+δ))
    (h3 : R*s.step (1/2) ≤ g * 5.74 * (1+δ))
    (h4 : g * 7.07 * (1-δ) ≤ R*s.step 1)
    (h5 : g * 0.07 * (1-δ) ≤ R*t.step (1/2)) :
    (11.75 : ℝ) / 363.43 ≤ δ := by
  apply le_of_mul_le_mul_left _ hg
  linarith only [cross_period s t hr, h1, h2, h3, h4, h5]

theorem offset_tradeoff (s t : Law) {R ε g b : ℝ} (hr : 0 ≤ R)
    (h1 : g * 7.26 + b - ε ≤ R*s.peak (1/2))
    (h2 : R*t.peak (1/2) ≤ g * 4.20 + b + ε)
    (h3 : R*s.step (1/2) ≤ g * 5.74 + b + ε)
    (h4 : g * 7.07 + b - ε ≤ R*s.step 1)
    (h5 : g * 0.07 + b - ε ≤ R*t.step (1/2)) :
    11.75 * g ≤ 5 * b + 67 * ε := by
  linarith only [cross_period s t hr, h1, h2, h3, h4, h5]

end PulseThermal.Half
