import Rearrangement
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set

namespace Santos

/-- The temperature response of unit-amplitude baths is bounded by the
remaining mass of a nonnegative response kernel. -/
theorem abs_response_le {k h : ℝ → ℝ}
    (hk : IntegrableOn k (Ici 0)) (hk0 : ∀ s ∈ Ici (0 : ℝ), 0 ≤ k s)
    (hh : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hb : ∀ s ∈ Ici (0 : ℝ), |h s| ≤ 1) :
    |response k h| ≤ ∫ s in Ici (0 : ℝ), k s := by
  have hsμ : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), s ∈ Ici (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ici
  have bh : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), ‖h s‖ ≤ 1 :=
    hsμ.mono fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs
  have ihk := hk.bdd_mul' hh bh
  apply abs_integral_le_integral_abs.trans (integral_mono_ae ihk.abs hk ?_)
  filter_upwards [hsμ] with s hs
  have hk' := hk0 s hs
  rw [abs_mul, abs_of_nonneg hk']
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb s hs) hk'

/-- A synchronous swap has twice the kernel mass at ages greater than the
waiting time, less the total kernel mass. -/
theorem synchronous_response_eq_tail {k : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hk : IntegrableOn k (Ici 0)) :
    response k (synchronous a) =
      2 * (∫ s in Ioi a, k s) - ∫ s in Ici (0 : ℝ), k s := by
  have hfun : (fun s => synchronous a s * k s) =
      (fun s => 2 * (Ioi a).indicator k s - k s) := by
    funext s
    by_cases hs : s ≤ a
    · have hout : s ∉ Ioi a := not_lt.mpr hs
      simp [synchronous, hs, hout]
    · have hin : s ∈ Ioi a := lt_of_not_ge hs
      simp [synchronous, hs, hin, two_mul]
  have inter : Ici (0 : ℝ) ∩ Ioi a = Ioi a :=
    inter_eq_right.mpr (fun _ hs => ha.trans (le_of_lt hs))
  unfold response
  rw [hfun, integral_sub ((hk.indicator measurableSet_Ioi).const_mul (2 : ℝ)) hk,
    integral_const_mul, setIntegral_indicator measurableSet_Ioi, inter]

/-- The synchronous convolution is the relaxation-function formula for the
signed sample-temperature difference used in the delayed-cooling model. -/
theorem synchronous_response_eq {g E : ℝ → ℝ}
    (hint : ∀ t ≥ 0, IntegrableOn (fun s => g (t + s)) (Ici 0))
    (htail : ∀ t ≥ 0, ∀ a ≥ 0, (∫ s in Ioi a, g (t+s)) = E (t+a))
    {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) :
    response (fun s => g (t+s)) (synchronous w) = 2 * E (t+w) - E t := by
  rw [synchronous_response_eq_tail hw (hint t ht), htail t ht w hw,
    integral_Ici_eq_integral_Ioi, htail t ht 0 le_rfl, add_zero]

end Santos
