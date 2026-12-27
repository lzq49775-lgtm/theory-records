import ExtremeBase
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
A strict bound for every feasible redistribution at a common initial
cold outlet. The finite hot capacity is used in upper_z_lt. The competitor
can close any branches. Only initial flows must be strictly positive.
-/

noncomputable section
namespace Outlet.Extreme
open Real Adjust Filter Finset
open scoped Topology

variable {r w x : ℝ}

theorem upper_logRise_exp (hr1 : r < 1) : exp (-logRise r) = 1 - r := by
  rw [logRise, neg_neg, exp_log (sub_pos.mpr hr1)]

theorem upper_theta_gt_one (hr : 0 < r) (hr1 : r < 1) : 1 < theta r := by
  rw [theta, one_lt_div hr, logRise]
  have h := log_lt_sub_one_of_pos (sub_pos.mpr hr1) (sub_lt_self 1 hr).ne
  linarith only [h]

theorem upper_marginal_bounds (hr : 0 < r) (hr1 : r < 1) :
    0 < marginal r ∧ marginal r < 1 := by
  have ht := upper_theta_gt_one hr hr1
  unfold marginal
  refine ⟨sub_pos.mpr ?_, sub_lt_self _ (mul_pos (one_pos.trans ht) (exp_pos _))⟩
  rw [← neg_sub (theta r) 1, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  simpa only [sub_add_cancel] using add_one_lt_exp (sub_pos.mpr ht).ne'

/-- Denominator-free form of the gain identity, also valid at z = 0. -/
theorem upper_gain_formula (z : ℝ) :
    (1 - exp (-z)) ^ 2 * gain z = 1 - (1 + z) * exp (-z) := by
  have he : 1 - exp (-z) = z * E (-z) := by linarith only [E_equation (-z)]
  have hi : 0 < I z + I (-z) := add_pos (integralM_pos _ _) (integralM_pos _ _)
  calc
    _ = exp (-z) * (z ^ 2 * I z) := by
      rw [he, mul_pow, E_square, add_comm (I (-z)), gain]
      field_simp
      ring
    _ = _ := by
      rw [I, integralM_base, mul_sub, mul_sub, ← exp_add, neg_add_cancel, exp_zero]
      ring

theorem upper_gain_eval (hr1 : r < 1) :
    r ^ 2 * gain (logRise r) = r - (1-r) * logRise r := by
  have h := upper_gain_formula (logRise r)
  rw [upper_logRise_exp hr1, sub_sub_cancel] at h
  linarith only [h]

theorem upper_z_lt (p : UnitHX) (hx : 0 < x) :
    p.z x < logRise (p.cold x) := by
  obtain ⟨hc, hc1⟩ := p.cold_bounds hx
  apply exp_lt_exp.mp
  rw [logRise, exp_neg, exp_log (sub_pos.mpr hc1), ← one_div,
    lt_div_iff₀ (sub_pos.mpr hc1), ← p.terminal_gaps hx, UnitHX.hot]
  exact sub_lt_self _ (div_pos (mul_pos hx hc) p.hv)

theorem upper_g_lt (p : UnitHX) (hx : 0 < x) :
    p.g x < p.cold x - (1 - p.cold x) * logRise (p.cold x) := by
  obtain ⟨hc, hc1⟩ := p.cold_bounds hx
  rw [← upper_gain_eval hc1, UnitHX.g]
  exact mul_lt_mul_of_pos_left (gain_strict (upper_z_lt p hx)) (sq_pos_of_pos hc)

theorem upper_cold_diff (p : UnitHX) (hx : 0 < x) :
    HasDerivAt p.cold ((p.g x - p.cold x) / x) x := by
  have he : p.cold =ᶠ[𝓝 x] fun y => p.Q y / y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [UnitHX.Q, mul_div_cancel_left₀ _ hy.ne']
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (p.Q_diff hx).div (hasDerivAt_id' x) hx.ne' using 1
  dsimp only [UnitHX.Q]
  field_simp
  ring

/-- Differentiate flow times minus the logarithm of the cold terminal gap. -/
theorem upper_flux_diff (p : UnitHX) (hx : 0 < x) :
    HasDerivAt (fun y => y * logRise (p.cold y))
      (logRise (p.cold x) + (p.g x - p.cold x) / (1 - p.cold x)) x := by
  have ha := sub_pos.mpr (p.cold_bounds hx).2
  have hd := (((upper_cold_diff p hx).const_sub 1).log ha.ne').neg
  convert (hasDerivAt_id' x).mul hd using 1
  dsimp only [logRise]
  field_simp
  ring

theorem upper_flux_anti (p : UnitHX) (hw : 0 < w) (h : w < x) :
    x * logRise (p.cold x) < w * logRise (p.cold w) := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope
    (fun t => t * logRise (p.cold t))
    (fun t => logRise (p.cold t) + (p.g t - p.cold t) / (1 - p.cold t)) h
    (fun t ht => (upper_flux_diff p (hw.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => upper_flux_diff p (hw.trans ht.1))
  have hp := hw.trans hy.1
  have hn : (p.g y - p.cold y) / (1 - p.cold y) < -logRise (p.cold y) := by
    rw [div_lt_iff₀ (sub_pos.mpr (p.cold_bounds hp).2)]
    linarith only [upper_g_lt p hp]
  have hd : (x * logRise (p.cold x) - w * logRise (p.cold w)) / (x-w) < 0 := by
    linarith only [he, hn]
  exact sub_neg.mp (neg_of_div_neg_left hd (sub_pos.mpr h).le)

theorem upper_hotLimit_strict (p : UnitHX) (hw : 0 < w) (h : w < x)
    (hc : p.cold w = r) : p.Q x < w * hotLimit r (x / w) := by
  have hx := hw.trans h
  have hf := upper_flux_anti p hw h
  rw [hc] at hf
  have hh : -logRise r / (x / w) < -logRise (p.cold x) := by
    rw [div_div_eq_mul_div, div_lt_iff₀ hx]
    linarith only [hf]
  have he := exp_lt_exp.mpr hh
  rw [upper_logRise_exp (p.cold_bounds hx).2] at he
  rw [UnitHX.Q, hotLimit, ← mul_assoc, mul_div_cancel₀ _ hw.ne']
  exact mul_lt_mul_of_pos_left (by linarith only [he]) hx

/-- Supporting line for the limiting hot-side curve, from exp(a) ≥ 1 + a. -/
theorem upper_hotLimit_support (hr : 0 < r) {u : ℝ} (hu : 0 < u) :
    hotLimit r u ≤ r + marginal r * (u-r) := by
  let t := 1 - theta r
  let a := -logRise r / u - t
  have he : (u * theta r - r * theta r) * exp t ≤ u * exp (-logRise r / u) := by
    calc
      _ = u * ((a + 1) * exp t) := by
        have ht : r * theta r = logRise r := by
          rw [theta, mul_div_cancel₀ _ hr.ne']
        rw [ht]
        dsimp only [a, t]
        field_simp
        ring
      _ ≤ u * (exp a * exp t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_one_le_exp a)
          (exp_pos t).le) hu.le
      _ = _ := by rw [← exp_add, show a + t = -logRise r / u from sub_add_cancel _ _]
  unfold hotLimit marginal
  dsimp only [t] at he
  linarith only [he]

/-- For a nonincreasing flow the two weak caps are the nominal duty and
the new flow. At each point at least one of them is strict. -/
theorem upper_nonincrease (p : UnitHX) (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (hc : p.cold w = r) (hx : 0 ≤ x) (h : x ≤ w) :
    p.Q x < w * r + marginal r * (x - w * r) := by
  obtain ⟨hm, hm1⟩ := upper_marginal_bounds hr hr1
  have hwq : p.Q w = w * r := by rw [UnitHX.Q, hc]
  have hq : p.Q x ≤ w * r := by
    rcases h.eq_or_lt with hxw | hxw
    · exact ((congrArg p.Q hxw).trans hwq).le
    have ht := p.tangent hw hx hxw.ne
    have hn := mul_neg_of_pos_of_neg (p.g_bounds hw).1 (sub_neg.mpr hxw)
    linarith only [ht, hn, hwq]
  rcases lt_or_ge (w * r) x with hxw | hxw
  · exact hq.trans_lt (lt_add_of_pos_right _ (mul_pos hm (sub_pos.mpr hxw)))
  have he : x ≤ w * r + marginal r * (x - w * r) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hm1.le) (sub_nonneg.mpr hxw)]
  rcases hx.eq_or_lt with hz | hp
  · subst x
    rw [UnitHX.Q, zero_mul]
    linarith only [mul_pos (sub_pos.mpr hm1) (mul_pos hw hr)]
  exact (mul_lt_of_lt_one_right hp (p.cold_bounds hp).2).trans_le he

theorem upper_branch_support (p : UnitHX) (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (hc : p.cold w = r) (hx : 0 ≤ x) :
    p.Q x < w * r + marginal r * (x - w * r) := by
  rcases le_or_gt x w with h | h
  · exact upper_nonincrease p hr hr1 hw hc hx h
  have hu := div_pos (hw.trans h) hw
  refine (upper_hotLimit_strict p hw h hc).trans_le ?_
  refine (mul_le_mul_of_nonneg_left (upper_hotLimit_support hr hu) hw.le).trans_eq ?_
  rw [mul_add, mul_left_comm w (marginal r), mul_sub, mul_div_cancel₀ _ hw.ne']

/-- Strict relative gain bound for every finite nonempty network, including
competitors with zero flows. The denominator is the initial recovered heat. -/
theorem strict_upper {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → UnitHX) (w x : ι → ℝ) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hw : ∀ i, 0 < w i) (hc : ∀ i, (P i).cold (w i) = r) (hf : feasible w x) :
    total P x / total P w - 1 < bound r := by
  have hwq : total P w = (∑ i, w i) * r := by
    rw [total, sum_mul]
    exact sum_congr rfl (fun i _ => by rw [UnitHX.Q, hc])
  have hp : 0 < total P w := by
    rw [hwq]
    exact mul_pos (sum_pos (fun i _ => hw i) univ_nonempty) hr
  have hu : total P x < ∑ i, (w i * r + marginal r * (x i - w i * r)) :=
    sum_lt_sum_of_nonempty univ_nonempty
      (fun i _ => upper_branch_support (P i) hr hr1 (hw i) (hc i) (hf.2 i))
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hf.1, ← sum_mul] at hu
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hp, hwq, bound]
  refine hu.trans_eq ?_
  field_simp
  ring

end Outlet.Extreme
