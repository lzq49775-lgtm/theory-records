import FixedRates
import FixedInverse
import FixedShape

/-! Prescribe a relative cold rise s and vary the hot-side NTU h.
The logarithmic residual at a lower s decreases faster. -/
noncomputable section
namespace Outlet.Extreme
open Adjust Real Set

def fixedResidual (s h : ℝ) := 1 - s * L h / (h - fixedT s h)

theorem fixed_residual_pos {s : ℝ} (hs : s ∈ Ioo 0 1) (h : ℝ) :
    0 < fixedResidual s h :=
  sub_pos.mpr (fixed_duty_lt_one hs (fixedT_spec hs h).1 (fixedT_spec hs h).2)

theorem fixed_scale_strict {h u v : ℝ} (hu : u < v) (hv : v < h) :
    fixedScale h v < fixedScale h u := by
  have hu' := hu.trans hv
  have h₁ : (I h-I u)/(h-u) < (I h-I v)/(h-v) := by
    rw [← neg_div_neg_eq (I h - I u),← neg_div_neg_eq (I h - I v)]
    simp only [neg_sub]
    exact fixed_I_convex.secant_strict_mono (mem_univ _) (mem_univ _) (mem_univ _)
      hu'.ne hv.ne hu
  have h₂ : (h-v)/(I h-I v) < (h-u)/(I h-I u) := by
    simpa only [one_div,inv_div] using one_div_lt_one_div_of_lt
      (div_pos (sub_pos.mpr (I_strict hu')) (sub_pos.mpr hu')) h₁
  have h₃ : I v / E v < I u / E u := fixed_I_anti hu
  exact add_lt_add_left (mul_lt_mul_of_pos_left h₂
    (mul_pos (E_pos h) (div_pos (integralM_pos 0 v) (E_pos v))) |>.trans
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₃ (E_pos h))
        (div_pos (sub_pos.mpr hu') (sub_pos.mpr (I_strict hu'))))) h

theorem fixed_decay_strict {r m h : ℝ} (hm : m ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (hl : m < r) (hh : 0 ≤ h) :
    fixedDecay h (fixedT r h) < fixedDecay h (fixedT m h) := by
  have ht := (fixedT_spec hm h).1
  exact div_lt_div_of_pos_left (fixed_L_pos h) (fixed_scale_pos hh ht)
    (fixed_scale_strict (fixedT_anti hm hr hl h) ht)

theorem fixed_duty_diff {s h : ℝ} (hs : s ∈ Ioo 0 1) (hh : 0 ≤ h) :
    HasDerivAt (fun z => s*L z/(z-fixedT s z))
      ((s*L h/(h-fixedT s h))*((I h-I (fixedT s h))/(E h*(1+h*I (fixedT s h))))) h := by
  obtain ⟨ht,he⟩ := fixedT_spec hs h
  have hp := sub_pos.mpr ht
  have hg := fixed_L_pos h
  have h₁ := (L_diff h).const_mul s
  have h₂ := (hasDerivAt_id' h).sub (fixedT_diff hs h)
  rw [← fixed_drop_ratio hh, ← fixed_gain_ratio h,
    ← fixed_aux_ratio hs hh ht he (fixed_gain_ratio _)]
  convert h₁.div h₂ hp.ne' using 1
  change _ = (s*gain h*(h-fixedT s h)-s*L h*(1-1/(1+s/(1-s)*gain (fixedT s h)))) /
    (h-fixedT s h)^2
  have ha : 0 < 1+s/(1-s)*gain (fixedT s h) :=
    add_pos one_pos (mul_pos (div_pos hs.1 (sub_pos.mpr hs.2)) (gain_bounds _).1)
  field_simp
  ring

theorem fixed_residual_diff {s h : ℝ} (hs : s ∈ Ioo 0 1) (hh : 0 ≤ h) :
    HasDerivAt (fixedResidual s) (-(fixedResidual s h * fixedDecay h (fixedT s h))) h := by
  have hd := (fixed_duty_diff hs hh).const_sub 1
  rw [fixed_ratio_decay hs hh (fixedT_spec hs h).1 (fixedT_spec hs h).2] at hd
  exact hd

theorem fixed_log_diff {s h : ℝ} (hs : s ∈ Ioo 0 1) (hh : 0 ≤ h) :
    HasDerivAt (fun z => log (fixedResidual s z)) (-fixedDecay h (fixedT s h)) h := by
  have hp := fixed_residual_pos hs h
  convert (fixed_residual_diff hs hh).log hp.ne' using 1
  field_simp
  exact mul_comm _ _

theorem fixed_contraction {r m h : ℝ} (hm : m ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (hl : m < r) (hh : 0 < h) :
    fixedResidual m h / fixedResidual r h < fixedResidual m 0 / fixedResidual r 0 := by
  let f (z : ℝ) := log (fixedResidual m z) - log (fixedResidual r z)
  let d (z : ℝ) := -fixedDecay z (fixedT m z) - -fixedDecay z (fixedT r z)
  have hd (z : ℝ) (hz : 0 ≤ z) : HasDerivAt f (d z) z :=
    (fixed_log_diff hm hz).sub (fixed_log_diff hr hz)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d hh
    (fun a ha => (hd a ha.1).continuousAt.continuousWithinAt)
    (fun a ha => hd a ha.1.le)
  have hn : d z < 0 := sub_neg.mpr (neg_lt_neg (fixed_decay_strict hm hr hl hz.1.le))
  rw [he,div_lt_iff₀ (sub_pos.mpr hh),zero_mul] at hn
  have hlt : f h < f 0 := sub_neg.mp hn
  apply lt_of_not_ge
  intro h
  have hlog := log_le_log (div_pos (fixed_residual_pos hm 0) (fixed_residual_pos hr 0)) h
  rw [log_div (fixed_residual_pos hm 0).ne' (fixed_residual_pos hr 0).ne',
    log_div (fixed_residual_pos hm _).ne' (fixed_residual_pos hr _).ne'] at hlog
  exact (not_le_of_gt hlt) hlog

end Outlet.Extreme
