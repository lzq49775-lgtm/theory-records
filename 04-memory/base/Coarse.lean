import Rearrangement

/-! A two-time estimate for ordered kernels sharing a bounded input. -/

open MeasureTheory Set Santos

namespace SpectralMemory

/-- A normalized initial kernel dominates every nonnegative later kernel.
The same input enters both responses, yielding a single joint bound. -/
theorem two_time_bound {g k h : ℝ → ℝ}
    (hg : IntegrableOn g (Ici 0)) (hk : IntegrableOn k (Ici 0))
    (hk0 : ∀ s ∈ Ici (0 : ℝ), 0 ≤ k s)
    (hkg : ∀ s ∈ Ici (0 : ℝ), k s ≤ g s)
    (hnorm : (∫ s in Ici (0 : ℝ), g s) = 1)
    (hh : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hb : ∀ s ∈ Ici (0 : ℝ), |h s| ≤ 1) :
    response g h - 2 * response k h ≤ 1 := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hsμ : ∀ᵐ s ∂μ, s ∈ Ici (0 : ℝ) := ae_restrict_mem measurableSet_Ici
  have bh : ∀ᵐ s ∂μ, ‖h s‖ ≤ 1 :=
    hsμ.mono fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs
  have ihg := hg.bdd_mul' hh bh
  have ihk := hk.bdd_mul' hh bh
  have pointwise : ∀ᵐ s ∂μ, h s * g s - 2 * (h s * k s) ≤ g s := by
    filter_upwards [hsμ] with s hs
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hb s hs)
    have h₁ := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr (hkg s hs))
    have h₂ := mul_nonneg (sub_nonneg.mpr hlo) (hk0 s hs)
    nlinarith only [h₁, h₂]
  have bound := integral_mono_ae (ihg.sub (ihk.const_mul (2 : ℝ))) hg pointwise
  change (∫ s in Ici (0 : ℝ), h s * g s - 2 * (h s * k s)) ≤
    ∫ s in Ici (0 : ℝ), g s at bound
  rw [integral_sub ihg (ihk.const_mul (2 : ℝ)), integral_const_mul, hnorm] at bound
  exact bound

#print axioms two_time_bound

end SpectralMemory
