import PulseThermal.FreeSign

/-! A small uniform error forces a nonzero signed response difference,
a finite range of admissible times, and a lower bound on noise gain. -/
noncomputable section
namespace PulseThermal.Free

variable {a b c u v U V r : ℝ}

theorem grid_box (hV : 0 < V) (hvu : V < U) (hr : r ≤ 0.0013) (ha : |1-a| ≤ r)
    (h0 : |1/2-(a+b+c)| ≤ r) (h1 : |3/4-(a+b*U+c*V)| ≤ r)
    (h2 : |9/10-(a+b*U^2+c*V^2)| ≤ r)
    (h3 : |27/28-(a+b*U^3+c*V^3)| ≤ r) :
    0.001 ≤ V ∧ U ≤ 0.388 ∧ 0.05 ≤ -b*(U-V) ∧ 0.05 ≤ c*(U-V) := by
  let Y0 := -b-c
  let Y1 := -b*U-c*V
  let Y2 := -b*U^2-c*V^2
  let Y3 := -b*U^3-c*V^3
  have hY0 : 0 ≤ Y0 ∧ Y0 ≤ 0.503 := by
    unfold Y0
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp h0,hr]
  have hY1 : 0.247 ≤ Y1 ∧ Y1 ≤ 0.253 := by
    unfold Y1
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp h1,hr]
  have hY2 : 0 < Y2 ∧ Y2 ≤ 0.11 := by
    unfold Y2
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp h2,hr]
  have h21 : 0.0004 ≤ Y2-0.388*Y1 := by
    unfold Y1 Y2
    linarith only [abs_le.mp ha,abs_le.mp h1,abs_le.mp h2,hr]
  have h32 : Y3-0.388*Y2 < 0 := by
    unfold Y2 Y3
    linarith only [abs_le.mp ha,abs_le.mp h2,abs_le.mp h3,hr]
  have hb := grid_sign hvu.le hr ha h0 h1 h2 h3
  have hc : 0 < c := by
    by_contra! hn
    have e : 0 ≤ Y0*Y2-Y1^2 := by
      rw [show Y0*Y2-Y1^2 = b*c*(U-V)^2 by unfold Y0 Y1 Y2; ring]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hb.le hn) (sq_nonneg _)
    have eg := mul_le_mul hY0.2 hY2.2 hY2.1.le (by norm_num)
    have ef := mul_self_le_mul_self (by norm_num) hY1.1
    simp only [Y0,Y1,Y2] at e eg ef
    linarith only [e,eg,ef]
  have hu : U ≤ 0.388 := by
    have e : 0 ≤ Y3-U*Y2 := by
      rw [show Y3-U*Y2 = c*V^2*(U-V) by unfold Y2 Y3; ring]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hvu.le)
    exact le_of_mul_le_mul_right ((sub_nonneg.mp e).trans (sub_neg.mp h32).le) hY2.1
  have eq : c*(U-V) = Y1-U*Y0 := by unfold Y0 Y1; ring
  have eq' : -b*(U-V) = Y1-V*Y0 := by unfold Y0 Y1; ring
  have hU := hV.trans hvu
  have hcu : c*(U-V) ≤ 0.253 := by
    rw [eq]
    exact (sub_le_self _ (mul_nonneg hU.le hY0.1)).trans hY1.2
  have hv : 0.001 ≤ V := by
    have e : c*(U-V)*V = Y2-U*Y1 := by unfold Y1 Y2; ring
    have h := mul_le_mul_of_nonneg_right hu (le_trans (by norm_num) hY1.1)
    simp only [Y1,Y2] at e h h21
    linarith only [e,h,h21,mul_le_mul_of_nonneg_right hcu hV.le]
  refine ⟨hv,hu,?_,?_⟩
  · rw [eq']
    exact le_trans (by norm_num : (0.05:ℝ) ≤ 0.247-0.388*0.503)
      (sub_le_sub hY1.1 (mul_le_mul (hvu.le.trans hu) hY0.2 hY0.1 (by norm_num)))
  · rw [eq]
    exact le_trans (by norm_num : (0.05:ℝ) ≤ 0.247-0.388*0.503)
      (sub_le_sub hY1.1 (mul_le_mul hu hY0.2 hY0.1 (by norm_num)))

theorem power_gap (hu : 0 < u) (hv : u < v) :
    (1/9:ℝ)^u-(1/9:ℝ)^v ≤ 8*(v-u) := by
  have hp : (0:ℝ) < 1/9 := by norm_num
  have h0 := Real.rpow_pos_of_pos hp u
  have h1 := Real.rpow_le_one hp.le (by norm_num) hu.le
  have he : (1/9:ℝ)^v = (1/9:ℝ)^u * Real.exp (Real.log (1/9)*(v-u)) := by
    rw [← Real.rpow_def_of_pos hp,← Real.rpow_add hp,add_sub_cancel]
  have hlog : -8 ≤ Real.log (1/9) := by
    rw [one_div,Real.log_inv]
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 9 by norm_num)]
  have he' : 1-8*(v-u) ≤ Real.exp (Real.log (1/9)*(v-u)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr hv.le)]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left he' h0.le,
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hv.le)]

structure Framed (u v b c : ℝ) : Prop where
  lo : 1/4 ≤ u
  hi : v ≤ 4
  sep : u < v
  left : 0.005 ≤ -b*(v-u)
  right : 0.005 ≤ c*(v-u)

theorem framed (hu : 0 < u) (hv : u < v) (hr : r ≤ 0.0013)
    (h : ∀ x ∈ UnitSeg, |kernel (1/2) x - plane u v a b c x| ≤ r) : Framed u v b c := by
  have h0 := h 0 ⟨le_rfl,zero_le_one⟩
  rw [kernel_zero (by norm_num : (0:ℝ) < 1/2),plane,Real.zero_rpow hu.ne',
      Real.zero_rpow (hu.trans hv).ne'] at h0
  simp only [mul_zero,add_zero] at h0
  have site (n : ℕ) :
      |1/(1+(1/3:ℝ)^n) - (a+b*((1/9:ℝ)^u)^n+c*((1/9:ℝ)^v)^n)| ≤ r := by
    have hx : (1/9:ℝ)^n ∈ UnitSeg := ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
    have H := h _ hx
    rw [Half.eval hx,plane,rational_power,rational_power,rational_power,rational_second] at H
    exact H
  have hp : (0:ℝ) < 1/9 := by norm_num
  have hvu := Real.rpow_lt_rpow_of_exponent_gt hp (by norm_num) hv
  have H := grid_box (b := b) (c := c) (Real.rpow_pos_of_pos hp v) hvu hr h0
    (by simpa only [pow_zero,mul_one,show (1:ℝ)+1=2 by norm_num] using site 0)
    (by simpa only [pow_one,show (1:ℝ)/(1+1/3)=3/4 by norm_num] using site 1)
    (by simpa only [show (1:ℝ)/(1+(1/3)^2)=9/10 by norm_num] using site 2)
    (by simpa only [show (1:ℝ)/(1+(1/3)^3)=27/28 by norm_num] using site 3)
  obtain ⟨hl,hh,hb,hc⟩ := H
  refine ⟨?_,?_,hv,?_,?_⟩
  · by_contra! hx
    have hpow := pow_le_pow_left₀ (Real.rpow_pos_of_pos hp u).le hh 4
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le] at hpow
    have he := Real.rpow_lt_rpow_of_exponent_gt hp (by norm_num)
      (show u*((4:ℕ):ℝ) < 1 by push_cast; linarith only [hx])
    rw [Real.rpow_one] at he
    linarith only [he,hpow]
  · by_contra! hx
    have he := Real.rpow_lt_rpow_of_exponent_gt hp (by norm_num) hx
    norm_num at he
    linarith only [hl,he]
  · have hbn : 0 ≤ -b := nonneg_of_mul_nonneg_left (by linarith only [hb] :
      0 ≤ -b*((1/9:ℝ)^u-(1/9:ℝ)^v)) (sub_pos.mpr hvu)
    linarith only [hb,mul_le_mul_of_nonneg_left (power_gap hu hv) hbn]
  · have hcn : 0 ≤ c := nonneg_of_mul_nonneg_left (by linarith only [hc] :
      0 ≤ c*((1/9:ℝ)^u-(1/9:ℝ)^v)) (sub_pos.mpr hvu)
    linarith only [hc,mul_le_mul_of_nonneg_left (power_gap hu hv) hcn]

end PulseThermal.Free
