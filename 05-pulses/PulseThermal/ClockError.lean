import PulseThermal.Localization

/-! Perturbations of step times and duty. All times are in units of
one actual pulse period. Pulse trains are periodic with fixed duty. -/
noncomputable section
open Set
namespace PulseThermal.ClockError

variable {x a b : ℝ}

def stepCost (a b : ℝ) := |a-b| / (Real.exp 1 * min a b)
def dutyCost (a b : ℝ) := |a-b| / min 1 (2 * min a b)

theorem log_bound (hx : 0 < x) (ha : 0 < a) :
    x^a * (-Real.log x) ≤ 1 / (Real.exp 1*a) := by
  have hh := Real.add_one_le_exp (-(Real.log x*a)-1)
  have h : 0 < Real.exp 1 * a := mul_pos (Real.exp_pos _) ha
  rw [Real.exp_sub,Real.exp_neg,← Real.rpow_def_of_pos hx] at hh
  have he := (le_div_iff₀ (Real.exp_pos 1)).mp hh
  rw [← one_div,le_div_iff₀ (Real.rpow_pos_of_pos hx _)] at he
  rw [le_div_iff₀ h]
  linarith only [he]

theorem decrease (hx : 0 < x) (a b : ℝ) :
    x^a-x^b ≤ (b-a) * (x^a * (-Real.log x)) := by
  have h := Real.add_one_le_exp (Real.log x*(b-a))
  rw [← Real.rpow_def_of_pos hx] at h
  have ht := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hx.le a)
  rw [← Real.rpow_add hx,add_sub_cancel] at ht
  linarith only [ht]

theorem power_diff (hx : x ∈ UnitSeg) (ha : 0 < a) (hb : 0 < b) :
    |x^a-x^b| ≤ stepCost a b := by
  have ordered {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : |x^s-x^t| ≤ stepCost s t := by
    unfold stepCost
    rw [min_eq_left hst,abs_of_nonpos (sub_nonpos.mpr hst),neg_sub]
    rcases hx.1.eq_or_lt with hz|hz
    · rw [← hz,Real.zero_rpow hs.ne',Real.zero_rpow (hs.trans_le hst).ne',sub_zero,abs_zero]
      exact div_nonneg (sub_nonneg.mpr hst) (mul_pos (Real.exp_pos 1) hs).le
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge hz hx.2 hst))]
    exact (decrease hz s t).trans (by
      simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left (log_bound hz hs) (sub_nonneg.mpr hst))
  rcases le_total a b with h|h
  · exact ordered ha h
  · rw [abs_sub_comm]
    simpa only [stepCost,min_comm b a,abs_sub_comm b a] using ordered hb h

theorem log_quadratic (hx : x ∈ OpenUnit) : -2*x*Real.log x ≤ 1-x^2 := by
  let f := fun t : ℝ => 1-t^2+2*(t*Real.log t)
  let g := fun t : ℝ => -2*t+2*(Real.log t+1)
  have h (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have hd := hasDerivAt_id' t
    convert (((hd.pow 2).const_sub 1).add ((hd.mul (Real.hasDerivAt_log ht.ne')).const_mul 2)) using 1
    unfold g
    norm_num [ht.ne']
  have h1 : ∀ t ∈ OpenUnit, g t < 0 := by
    intro t ht
    unfold g
    linarith only [Real.log_lt_sub_one_of_pos ht.1 ht.2.ne]
  have hf := (rightJet_of_deriv h).pos_of_neg (by simp [f]) h1 hx
  unfold f at hf
  linarith only [hf]

theorem log_duty (hx : x ∈ OpenUnit) (ha : 0 < a) :
    x^a*(-Real.log x) ≤ (1-x)/min 1 (2*a) := by
  rw [le_div_iff₀ (lt_min zero_lt_one (by positivity : 0 < 2*a))]
  have h {r : ℝ} (hr : 0 < r) (hr1 : 2*r ≤ 1) :
      x^r*(-Real.log x)*(2*r) ≤ 1-x := by
    have ht := log_quadratic (x := x^r)
      ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_lt_one hx.1.le hx.2 hr⟩
    rw [Real.log_rpow hx.1,← Real.rpow_two,← Real.rpow_mul hx.1.le] at ht
    have he := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hr1
    rw [Real.rpow_one] at he
    rw [mul_comm r 2] at ht
    linarith only [he,ht]
  rcases le_total (2*a) 1 with hle|hle
  · rw [min_eq_right hle]
    exact h ha hle
  · rw [min_eq_left hle,mul_one]
    have ht := h (r := 1/2) (by norm_num) (by norm_num)
    rw [show (2:ℝ)*(1/2)=1 by norm_num,mul_one] at ht
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith only [hle] : 1/2 ≤ a))
      (neg_nonneg.mpr (Real.log_neg hx.1 hx.2).le)).trans ht

theorem kernel_diff (hx : x ∈ OpenUnit) (ha : 0 < a) (hb : 0 < b) :
    |kernel a x-kernel b x| ≤ dutyCost a b := by
  have ordered {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : |kernel s x-kernel t x| ≤ dutyCost s t := by
    unfold dutyCost
    rw [min_eq_left hst,abs_of_nonpos (sub_nonpos.mpr hst),neg_sub,abs_sub_comm,
      kernel_formula _ hx.2.ne,kernel_formula _ hx.2.ne,← sub_div,sub_sub_sub_cancel_left,
      abs_div,abs_of_pos (sub_pos.mpr hx.2),abs_of_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hst)),
      div_le_iff₀ (sub_pos.mpr hx.2)]
    exact (decrease hx.1 s t).trans ((mul_le_mul_of_nonneg_left (log_duty hx hs)
      (sub_nonneg.mpr hst)).trans_eq (by ring))
  rcases le_total a b with h|h
  · exact ordered ha h
  · rw [abs_sub_comm]
    simpa only [dutyCost,min_comm b a,abs_sub_comm b a] using ordered hb h

theorem average_bound (μ : Law) (f g : ℝ → ℝ) {B : ℝ}
    (h : ∀ i, |f (μ.x i) - g (μ.x i)| ≤ B) : |μ.avg f - μ.avg g| ≤ B := by
  have h1 : μ.avg (fun _ => -B) ≤ μ.avg (fun x => f x - g x) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le.mp (h i)).1 (μ.positive i)
  have h2 : μ.avg (fun x => f x - g x) ≤ μ.avg (fun _ => B) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (abs_le.mp (h i)).2 (μ.positive i)
  rw [Law.avg_const,Law.avg_sub] at h1 h2
  exact abs_le.mpr ⟨h1,h2⟩

theorem step_diff (μ : Law) (ha : 0 < a) (hb : 0 < b) :
    |μ.step a-μ.step b| ≤ stepCost a b := by
  rw [Law.step_eq,Law.step_eq,sub_sub_sub_cancel_left,abs_sub_comm]
  exact average_bound μ _ _ fun i => power_diff (μ.support i) ha hb

theorem peak_diff {μ : Law} (hμ : μ.Physical) (ha : 0 < a) (hb : 0 < b) :
    |μ.peak a-μ.peak b| ≤ dutyCost a b :=
  average_bound μ _ _ fun i => kernel_diff (hμ i) ha hb

theorem step_mem (μ : Law) {p : ℝ} (hp : 0 ≤ p) : μ.step p ∈ UnitSeg := by
  have hl : μ.avg (fun _ => 0) ≤ μ.step p :=
    μ.avg_mono (fun _ hx => sub_nonneg.mpr (Real.rpow_le_one hx.1 hx.2 hp))
  have hu : μ.step p ≤ μ.avg (fun _ => 1) :=
    μ.avg_mono (fun _ hx => sub_le_self _ (Real.rpow_nonneg hx.1 _))
  rw [Law.avg_const] at hl hu
  exact ⟨hl,hu⟩

end PulseThermal.ClockError
