import AdjustLaws
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

/-!
The exponential moments Iₙ(u) = ∫₀¹ tⁿ (1-t) exp(ut) dt.
The derivative argument covers u = 0 as well as either flow direction.
-/
noncomputable section
namespace Adjust
open Real Set MeasureTheory Filter
open scoped Topology

def weight (n : ℕ) (u t : ℝ) := t^n * (1-t) * exp (u*t)
def integralM (n : ℕ) (u : ℝ) := ∫ t in (0:ℝ)..1, weight n u t

theorem weight_continuous (n : ℕ) (u : ℝ) : Continuous (weight n u) := by
  unfold weight
  fun_prop

theorem weight_integrable (n : ℕ) (u : ℝ) :
    IntervalIntegrable (weight n u) volume 0 1 :=
  (weight_continuous n u).intervalIntegrable _ _

theorem integralM_pos (n : ℕ) (u : ℝ) : 0 < integralM n u := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (weight_integrable n u) _ one_pos
  intro t ht
  exact mul_pos (mul_pos (pow_pos ht.1 _) (sub_pos.mpr ht.2)) (exp_pos _)

theorem weight_deriv (n : ℕ) (u t : ℝ) :
    HasDerivAt (fun v => weight n v t) (weight (n+1) u t) u := by
  convert (((hasDerivAt_id' u).mul_const t).exp.const_mul (t^n * (1-t))) using 1
  dsimp only [weight]
  ring

theorem integralM_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (integralM n) (integralM (n+1) u) u := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hbound : ∀ᵐ t ∂μ, ∀ v ∈ Metric.ball u 1,
      ‖weight (n+1) v t‖ ≤ weight (n+1) (u+1) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro v hv
    have hv' : v < u + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hv
      linarith only [(abs_lt.mp hv).2]
    have ht' := mul_nonneg (pow_nonneg ht.1.le (n+1)) (sub_nonneg.mpr ht.2)
    rw [Real.norm_eq_abs, weight, weight, abs_of_nonneg (mul_nonneg ht' (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hv'.le ht.1.le)) ht'
  have hdiff : ∀ᵐ t ∂μ, ∀ v ∈ Metric.ball u 1,
      HasDerivAt (fun x => weight n x t) (weight (n+1) v t) v :=
    Eventually.of_forall (fun t v _ => weight_deriv n v t)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := weight n) (F' := weight (n+1)) (μ := μ) (x₀ := u) (bound := weight (n+1) (u+1))
    one_pos (Eventually.of_forall (fun v => (weight_continuous n v).aestronglyMeasurable))
    (weight_integrable n u).1 (weight_continuous (n+1) u).aestronglyMeasurable
    hbound (weight_integrable (n+1) (u+1)).1 hdiff
  unfold integralM
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact h.2

theorem integralM_at_zero : integralM 1 0 / integralM 0 0 = 1/3 := by
  have h₀ : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x => x - x^2/2) (weight 0 0 t) t := by
    intro t _
    have h := hasDerivAt_id' t
    convert h.sub ((h.pow 2).div_const 2) using 1
    simp [weight]
  have h₁ : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x => x^2/2 - x^3/3) (weight 1 0 t) t := by
    intro t _
    have h := hasDerivAt_id' t
    convert ((h.pow 2).div_const 2).sub ((h.pow 3).div_const 3) using 1
    simp [weight]
    ring
  unfold integralM
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h₀ (weight_integrable 0 0),
      intervalIntegral.integral_eq_sub_of_hasDerivAt h₁ (weight_integrable 1 0)]
  norm_num

theorem integralM_base (u : ℝ) : u^2 * integralM 0 u = exp u - 1 - u := by
  let f := fun t : ℝ => (u*(1-t)+1) * exp (u*t)
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt f (u^2 * weight 0 u t) t := by
    intro t _
    have hi := hasDerivAt_id' t
    convert ((((hi.const_sub 1).const_mul u).add_const 1).mul ((hi.const_mul u).exp)) using 1
    dsimp [weight]
    ring
  unfold integralM
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((weight_integrable 0 u).const_mul _)]
  simp [f]
  ring

theorem integralM_first (u : ℝ) :
    u^3 * integralM 1 u = (u-2) * exp u + u + 2 := by
  have he : (fun v => v^2 * integralM 0 v) = (fun v => exp v - 1 - v) :=
    funext integralM_base
  have h := ((hasDerivAt_id' u).pow 2).mul (integralM_deriv 0 u)
  rw [he] at h
  have h' := h.unique (((hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id' u))
  norm_num at h'
  linarith only [congrArg (u * ·) h', integralM_base u]

theorem moment_integral (u : ℝ) : moment u = integralM 1 u / integralM 0 u := by
  by_cases hu : u = 0
  · rw [hu, integralM_at_zero]
    simp [moment]
  rw [moment, if_neg hu, div_eq_div_iff (E_gap hu).ne' (integralM_pos _ _).ne']
  have h₀ : u * (E u - 1) = u^2 * integralM 0 u := by
    rw [mul_sub, E_equation, mul_one, integralM_base]
  have h₁ : (u - 2) * E u + 2 = u^2 * integralM 1 u := by
    apply mul_left_cancel₀ hu
    linarith only [integralM_first u, congrArg ((u-2) * ·) (E_equation u)]
  rw [h₀, h₁]
  ring

end Adjust
end

noncomputable section
namespace Adjust
open Real Set MeasureTheory

theorem moment_pos (u : ℝ) : 0 < moment u := by
  rw [moment_integral]
  exact div_pos (integralM_pos _ _) (integralM_pos _ _)

def variance (u : ℝ) :=
  (integralM 2 u * integralM 0 u - integralM 1 u ^ 2) / (integralM 0 u)^2

theorem moment_deriv (u : ℝ) : HasDerivAt moment (variance u) u := by
  rw [show moment = fun v => integralM 1 v / integralM 0 v from funext moment_integral]
  convert (integralM_deriv 1 u).div (integralM_deriv 0 u) (integralM_pos _ _).ne' using 1
  simp only [variance, sq, Nat.reduceAdd]

theorem moment_continuous : Continuous moment :=
  continuous_iff_continuousAt.mpr fun u => (moment_deriv u).continuousAt

theorem variance_pos (u : ℝ) : 0 < variance u := by
  let D := integralM 0 u
  let N := integralM 1 u
  let f := fun t => D^2 * weight 2 u t - 2*D*N * weight 1 u t + N^2 * weight 0 u t
  have hp : 0 < ∫ t in (0:ℝ)..1, f t := by
    apply intervalIntegral.integral_pos one_pos
    · dsimp [f, weight]
      exact (show Continuous (fun t : ℝ => D^2 * (t^2*(1-t)*exp (u*t)) -
        2*D*N * (t^1*(1-t)*exp (u*t)) + N^2 * (t^0*(1-t)*exp (u*t))) by
          fun_prop).continuousOn
    · intro t ht
      have he : f t = (D*t-N)^2 * ((1-t)*exp (u*t)) := by
        dsimp [f, weight]
        ring
      rw [he]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr ht.2) (exp_pos _).le)
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa [f, weight] using (sq_pos_of_pos (integralM_pos 1 u))
  have h₀ := (weight_integrable 0 u).const_mul (N^2)
  have h₁ := (weight_integrable 1 u).const_mul (2*D*N)
  have h₂ := (weight_integrable 2 u).const_mul (D^2)
  dsimp only [f] at hp
  rw [intervalIntegral.integral_add (h₂.sub h₁) h₀, intervalIntegral.integral_sub h₂ h₁,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hp
  change 0 < D^2 * integralM 2 u - 2*D*N * N + N^2 * D at hp
  apply div_pos _ (sq_pos_of_pos (integralM_pos 0 u))
  apply pos_of_mul_pos_right _ (integralM_pos 0 u).le
  change 0 < D * (integralM 2 u * D - N^2)
  linarith only [hp]

theorem variance_lt_quarter (u : ℝ) : variance u < 1/4 := by
  have h : integralM 2 u < integralM 1 u := by
    apply sub_pos.mp
    unfold integralM
    rw [← intervalIntegral.integral_sub (weight_integrable 1 u) (weight_integrable 2 u)]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((weight_integrable 1 u).sub (weight_integrable 2 u)) _ one_pos
    intro t ht
    rw [show weight 1 u t - weight 2 u t = t * (1-t)^2 * exp (u*t) by
      dsimp [weight]; ring]
    exact mul_pos (mul_pos ht.1 (sq_pos_of_pos (sub_pos.mpr ht.2))) (exp_pos _)
  rw [variance, div_lt_iff₀ (sq_pos_of_pos (integralM_pos 0 u))]
  linarith only [mul_lt_mul_of_pos_right h (integralM_pos 0 u),
    sq_nonneg (integralM 1 u - integralM 0 u / 2)]

theorem moment_strict : StrictMono moment :=
  strictMono_of_hasDerivAt_pos moment_deriv variance_pos

theorem moment_slope {u v : ℝ} (h : u ≤ v) :
    moment v - moment u ≤ (v-u) / 4 := by
  rcases h.eq_or_lt with rfl | h'
  · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope moment variance h'
    moment_continuous.continuousOn (fun x _ => moment_deriv x)
  have hp := variance_lt_quarter c
  rw [hc, div_lt_iff₀ (sub_pos.mpr h')] at hp
  linarith only [hp]

end Adjust
end
