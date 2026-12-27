import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Tail integrals for finite exponential mixtures with positive rates.
The weights may be signed and the shifts need not be nonnegative. -/

open Filter MeasureTheory Set
open scoped Topology

namespace SpectralMemory

variable {ι : Type*} [Fintype ι]

private theorem mode_integrable {r : ℝ} (hr : 0 < r) (p t w : ℝ) :
    IntegrableOn (fun s => p * r * Real.exp (-r * (t+s))) (Ioi w) := by
  simp only [mul_add, Real.exp_add, ← mul_assoc]
  exact Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) w) _

theorem mixture_integrableOn_Ici (p : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (t w : ℝ) :
    IntegrableOn (fun s => ∑ i, p i * r i * Real.exp (-r i * (t+s))) (Ici w) := by
  apply integrableOn_Ici_iff_integrableOn_Ioi.mpr
  exact integrable_finset_sum Finset.univ (fun i _ => mode_integrable (hr i) (p i) t w)

/-- Exact mass after the cutoff, for an arbitrary shift of the kernel. -/
theorem mixture_integral_Ioi (p : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (t w : ℝ) :
    (∫ s in Ioi w, ∑ i, p i * r i * Real.exp (-r i * (t+s))) =
      ∑ i, p i * Real.exp (-r i * (t+w)) := by
  rw [integral_finset_sum Finset.univ (f := fun i s => p i * r i * Real.exp (-r i * (t+s)))
    (fun i _ => mode_integrable (hr i) (p i) t w)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_add, Real.exp_add, ← mul_assoc]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hr i))]
  field_simp [(hr i).ne']
  ring

theorem mixture_tail_continuous (p r : ι → ℝ) (t : ℝ) :
    Continuous (fun w => ∑ i, p i * Real.exp (-r i * (t+w))) := by
  exact continuous_finset_sum _ (fun i _ =>
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add continuous_id))))

theorem mixture_tail_tendsto_zero (p : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (t : ℝ) :
    Tendsto (fun w => ∑ i, p i * Real.exp (-r i * (t+w))) atTop (𝓝 0) := by
  have h : Tendsto (fun w : ℝ => t + w) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hsum : Tendsto (fun w => ∑ i, p i * Real.exp (-r i * (t+w))) atTop
      (𝓝 (∑ i, p i * (0 : ℝ))) := by
    refine tendsto_finset_sum _ (fun i _ => ?_)
    exact (Real.tendsto_exp_atBot.comp
      (h.const_mul_atTop_of_neg (neg_lt_zero.mpr (hr i)))).const_mul (p i)
  simpa only [mul_zero, Finset.sum_const_zero] using hsum

#print axioms mixture_integral_Ioi
#print axioms mixture_integrableOn_Ici
#print axioms mixture_tail_continuous
#print axioms mixture_tail_tendsto_zero

end SpectralMemory
