import ExtremeBase

/-! A sign bracket for the scalar equation implies a unique global maximum
on the whole positive half-line, including points outside the bracket. -/
noncomputable section
namespace Outlet.Extreme
open Real Adjust Set

def critical (b : ℝ) : ℝ :=
  let a := exp (-b)
  let t := b/(1-a)
  (t-1)*(1-a*t)-(exp (t-1)-t)

/-- Numerator of the ratio on the left side of equation (8). -/
def ratioNum (b : ℝ) : ℝ := 1 - (1+b) * exp (-b)

/-- Denominator of the ratio on the left side of equation (8). -/
def ratioDen (b : ℝ) : ℝ := b - 1 + exp (-b)

def balanceGap (b : ℝ) : ℝ := ratioNum b / ratioDen b - I (L b - 1)

theorem rise_pos_of_b {b : ℝ} (hb : 0 < b) : 0 < 1 - exp (-b) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))

theorem ratioDen_pos {b : ℝ} (hb : 0 < b) : 0 < ratioDen b := by
  unfold ratioDen
  linarith only [add_one_lt_exp (neg_ne_zero.mpr hb.ne')]

theorem ratioNum_diff (x : ℝ) : HasDerivAt ratioNum (x * exp (-x)) x := by
  have h := hasDerivAt_id' x
  convert (((h.const_add 1).mul h.neg.exp).const_sub 1) using 1
  ring

theorem ratioDen_diff (x : ℝ) :
    HasDerivAt ratioDen (x * exp (-x) * E x) x := by
  have h := hasDerivAt_id' x
  convert (h.sub_const 1).add h.neg.exp using 1
  rw [mul_right_comm, E_equation, sub_mul, ← exp_add, add_neg_cancel, exp_zero]
  ring

/-- Cauchy's mean value theorem gives D(b) = N(b) E(y), 0 < y < b.
As E increases strictly, the numerator of the quotient derivative is negative. -/
theorem left_ratio_anti : StrictAntiOn (fun b => ratioNum b / ratioDen b) (Ioi 0) := by
  have hd (b : ℝ) (hb : 0 < b) :=
    (ratioNum_diff b).div (ratioDen_diff b) (ratioDen_pos hb).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun b hb => (hd b hb).continuousAt.continuousWithinAt)
  rw [isOpen_Ioi.interior_eq]
  intro b hb
  obtain ⟨y, hy, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    ratioNum (fun x => x * exp (-x)) (show 0 < b from hb)
    (fun x _ => (ratioNum_diff x).continuousAt.continuousWithinAt)
    (fun x _ => ratioNum_diff x)
    ratioDen (fun x => x * exp (-x) * E x)
    (fun x _ => (ratioDen_diff x).continuousAt.continuousWithinAt)
    (fun x _ => ratioDen_diff x)
  have hD : ratioDen b = ratioNum b * E y := by
    apply mul_right_cancel₀ (mul_pos hy.1 (exp_pos (-y))).ne'
    rw [show ratioDen 0 = 0 by simp [ratioDen], show ratioNum 0 = 0 by simp [ratioNum],
      sub_zero, sub_zero] at he
    rw [he]
    ring
  have hN : 0 < ratioNum b := pos_of_mul_pos_left
    (hD ▸ ratioDen_pos hb : 0 < ratioNum b * E y) (E_pos _).le
  rw [(hd b hb).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (ratioDen_pos hb))
  apply sub_neg.mpr
  rw [hD, ← mul_assoc (ratioNum b) (b * exp (-b)), mul_comm (ratioNum b) (b * exp (-b)),
    mul_assoc (b * exp (-b)) (ratioNum b) (E b)]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (E_strict hy.2) hN)
    (mul_pos hb (exp_pos _))

theorem scalar_L_strict : StrictMono L :=
  strictMono_of_hasDerivAt_pos L_diff (fun x => (gain_bounds x).1)

theorem scalar_shift_pos {b : ℝ} (hb : 0 < b) : 0 < L b - 1 :=
  sub_pos.mpr (L_zero ▸ scalar_L_strict hb)

theorem balanceGap_anti : StrictAntiOn balanceGap (Ioi 0) := by
  intro b hb c hc h
  exact sub_lt_sub (left_ratio_anti hb hc h)
    (I_strict (sub_lt_sub_right (scalar_L_strict h) 1))

/-- The square multiplier does not affect the sign at any positive b. -/
theorem critical_factor {b : ℝ} (hb : 0 < b) :
    critical b = (L b - 1)^2 * balanceGap b := by
  have h₁ : L b - 1 = ratioDen b / (1 - exp (-b)) := by
    rw [L_formula hb.ne', ratioDen]
    field_simp [(rise_pos_of_b hb).ne']
    ring
  have h₂ : (L b - 1) * (ratioNum b / ratioDen b) = 1 - exp (-b) * L b := by
    rw [h₁, L_formula hb.ne']
    field_simp [(ratioDen_pos hb).ne', (rise_pos_of_b hb).ne']
    unfold ratioNum
    ring
  unfold critical balanceGap
  dsimp only
  rw [← L_formula hb.ne', mul_sub ((L b - 1)^2), show (L b - 1)^2 * I (L b - 1) =
    exp (L b - 1) - 1 - (L b - 1) from integralM_base _, sq, mul_assoc (L b - 1) (L b - 1), h₂]
  ring

theorem critical_signs {b : ℝ} (hb : 0 < b) (hz : critical b = 0) :
    (∀ c : ℝ, 0 < c → c < b → 0 < critical c) ∧
    (∀ c : ℝ, b < c → critical c < 0) := by
  have h : balanceGap b = 0 := by
    rw [critical_factor hb] at hz
    exact (mul_eq_zero.mp hz).resolve_left (sq_pos_of_pos (scalar_shift_pos hb)).ne'
  constructor
  · intro c hc hcb
    rw [critical_factor hc]
    exact mul_pos (sq_pos_of_pos (scalar_shift_pos hc))
      (h ▸ balanceGap_anti hc hb hcb)
  · intro c hbc
    have hc := hb.trans hbc
    rw [critical_factor hc]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (scalar_shift_pos hc))
      (h ▸ balanceGap_anti hb hc hbc)

theorem bound_reparam (x : ℝ) : bound (1 - exp (-x)) =
    exp (-x)/(1 - exp (-x)) *
      (1 - x/(1 - exp (-x)) * exp (1 - x/(1 - exp (-x)))) := by
  simp only [bound, marginal, theta, logRise, sub_sub_cancel, log_exp, neg_neg]

def peakScale (b : ℝ) : ℝ :=
  exp (-b) * exp (1 - b/(1 - exp (-b))) / (1 - exp (-b))^2

theorem peakScale_pos {b : ℝ} (hb : 0 < b) : 0 < peakScale b :=
  div_pos (mul_pos (exp_pos _) (exp_pos _)) (sq_pos_of_pos (rise_pos_of_b hb))

theorem bound_diff_of_b {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun x => bound (1 - exp (-x))) (peakScale b * critical b) b := by
  have hi := hasDerivAt_id' b
  have ha := hi.neg.exp
  have hr := ha.const_sub 1
  have hn := (rise_pos_of_b hb).ne'
  have ht := hi.div hr hn
  simp_rw [bound_reparam]
  convert (ha.div hr hn).mul ((ht.mul (ht.const_sub 1).exp).const_sub 1) using 1
  unfold peakScale critical
  dsimp only
  rw [show b / (1 - exp (-b)) - 1 = -(1 - b / (1 - exp (-b))) by ring, exp_neg (1 - _)]
  have he := (exp_pos (1 - b/(1 - exp (-b)))).ne'
  field_simp [hn, he]
  ring

/-- Strict monotonicity on the two sides, including the peak as an endpoint. -/
theorem peak_sides {b : ℝ} (hb : 0 < b) (hz : critical b = 0) :
    StrictMonoOn (fun x => bound (1 - exp (-x))) (Ioc 0 b) ∧
    StrictAntiOn (fun x => bound (1 - exp (-x))) (Ici b) := by
  obtain ⟨hl, hr⟩ := critical_signs hb hz
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioc 0 b)
      (fun _ hx => (bound_diff_of_b hx.1).continuousAt.continuousWithinAt)
    rw [interior_Ioc]
    intro x hx
    rw [(bound_diff_of_b hx.1).deriv]
    exact mul_pos (peakScale_pos hx.1) (hl x hx.1 hx.2)
  · apply strictAntiOn_of_deriv_neg (convex_Ici b)
      (fun _ hx => (bound_diff_of_b (hb.trans_le hx)).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro x hx
    rw [(bound_diff_of_b (hb.trans hx)).deriv]
    exact mul_neg_of_pos_of_neg (peakScale_pos (hb.trans hx)) (hr x hx)

theorem peak_of_critical {b : ℝ} (hb : 0 < b) (hz : critical b = 0) :
    ∀ c : ℝ, 0 < c → c ≠ b →
      bound (1 - exp (-c)) < bound (1 - exp (-b)) := by
  intro c hc hne
  obtain ⟨hl, hr⟩ := peak_sides hb hz
  rcases lt_or_gt_of_ne hne with h | h
  · exact hl ⟨hc, h.le⟩ ⟨hb, le_rfl⟩ h
  · exact hr (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h

theorem peak_of_critical_r {b : ℝ} (hb : 0 < b) (hz : critical b = 0)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (hne : r ≠ 1 - exp (-b)) :
    bound r < bound (1 - exp (-b)) := by
  have hc : 0 < logRise r := neg_pos.mpr (log_neg (sub_pos.mpr hr1) (sub_lt_self _ hr))
  have he : 1 - exp (-logRise r) = r := by
    rw [logRise, neg_neg, exp_log (sub_pos.mpr hr1), sub_sub_cancel]
  have hcb : logRise r ≠ b := by
    intro h
    exact hne (by rw [← h, he])
  simpa only [he] using peak_of_critical hb hz (logRise r) hc hcb

theorem global_peak (lo hi : ℝ) (hl : 0 < lo) (ho : lo < hi)
    (hp : 0 < critical lo) (hn : critical hi < 0) :
    ∃ b : ℝ, lo < b ∧ b < hi ∧ critical b = 0 ∧
      ∀ c : ℝ, 0 < c → c ≠ b →
        bound (1 - exp (-c)) < bound (1 - exp (-b)) := by
  have h : ContinuousOn critical (Icc lo hi) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hr := (rise_pos_of_b (hl.trans_le hx.1)).ne'
    unfold critical
    dsimp only
    fun_prop (disch := exact hr)
  obtain ⟨b, hb, hz⟩ := intermediate_value_Ioo' ho.le h (show 0 ∈ Ioo _ _ from ⟨hn, hp⟩)
  exact ⟨b, hb.1, hb.2, hz, peak_of_critical (hl.trans hb.1) hz⟩

end Outlet.Extreme

