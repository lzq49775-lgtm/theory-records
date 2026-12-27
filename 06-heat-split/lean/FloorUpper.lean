import ExtremeUpper
import ExtremeContacts

/-!
A minimum cold outlet on each operating branch. The cap u on the flow ratio
is implied by the measured outlet and the finite-hot-side inequality.
The comparison network may close branches. The initial duty is the denominator.
-/
noncomputable section
namespace Outlet.Extreme
open Real Finset

def floorRise (r u : ℝ) : ℝ := 1 - Real.exp (-logRise r / u)
def floorGain (r u : ℝ) : ℝ := (1-r)/r * ((hotLimit r u - r)/(u-r))

variable {r t u w x : ℝ}

theorem floor_upper_exponent (hr : 0 < r) (hr1 : r < 1) (ht : 0 < t) (h : t < u) :
    -logRise r / t < -logRise r / u := by
  have hb : 0 < logRise r := neg_pos.mpr (Real.log_neg (sub_pos.mpr hr1) (sub_lt_self _ hr))
  rw [div_lt_div_iff₀ ht (ht.trans h)]
  linarith only [mul_lt_mul_of_pos_left h hb]

theorem floor_upper_anti (hr : 0 < r) (hr1 : r < 1) (ht : 0 < t) (h : t < u) :
    floorRise r u < floorRise r t :=
  sub_lt_sub_left (exp_lt_exp.mpr (floor_upper_exponent hr hr1 ht h)) _

theorem floor_upper_bounds (hr : 0 < r) (hr1 : r < 1) (hu : 1 < u) :
    0 < floorRise r u ∧ floorRise r u < r := by
  have hb : 0 < logRise r := neg_pos.mpr (Real.log_neg (sub_pos.mpr hr1) (sub_lt_self _ hr))
  have h := floor_upper_anti hr hr1 one_pos hu
  have he : floorRise r 1 = r := by
    rw [floorRise, div_one, upper_logRise_exp hr1, sub_sub_cancel]
  refine ⟨sub_pos.mpr (exp_lt_one_iff.mpr ?_), h.trans_eq he⟩
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hb) (one_pos.trans hu)

/-- Even at an active outlet constraint, the finite receiver falls short
of the ideal flow ratio. -/
theorem floor_upper_flow (p : UnitHX) (hr : 0 < r) (hr1 : r < 1) (hu : 1 < u)
    (hw : 0 < w) (he : p.cold w = r) (hm : 0 < x → floorRise r u ≤ p.cold x) :
    x / w < u := by
  rcases le_or_gt x w with h | h
  · exact ((div_le_one hw).mpr h).trans_lt hu
  have hx := hw.trans h
  have hq := upper_hotLimit_strict p hw h he
  rw [UnitHX.Q, hotLimit, ← mul_assoc, mul_div_cancel₀ _ hw.ne'] at hq
  have hd : p.cold x < floorRise r (x / w) := lt_of_mul_lt_mul_left hq hx.le
  have hlt := (hm hx).trans_lt hd
  rcases lt_trichotomy (x / w) u with hl | heq | hg
  · exact hl
  · exact False.elim (hlt.ne (congrArg (floorRise r) heq.symm))
  · exact False.elim (hlt.asymm (floor_upper_anti hr hr1 (one_pos.trans hu) hg))

/-- The tangent of t * exp(-b/t) at u lies strictly below the curve at t < u. -/
theorem floor_upper_exp_tangent (hr : 0 < r) (hr1 : r < 1) (ht : 0 < t) (h : t < u) :
    ((t*u + logRise r * (t-u)) / u) * exp (-logRise r / u) <
      t * exp (-logRise r / t) := by
  have hu := ht.trans h
  let a := -logRise r / t - (-logRise r / u)
  have hn : a ≠ 0 := sub_ne_zero.mpr (floor_upper_exponent hr hr1 ht h).ne
  have he : (t*u + logRise r * (t-u)) / u = t * (a + 1) := by
    dsimp only [a]
    field_simp
    ring
  rw [he, mul_assoc]
  have hm := mul_lt_mul_of_pos_right (add_one_lt_exp hn) (exp_pos (-logRise r / u))
  rw [← exp_add, show a + -logRise r / u = -logRise r / t from sub_add_cancel _ _] at hm
  exact mul_lt_mul_of_pos_left hm ht

/-- The line through (r,r) and (u,hotLimit r u) dominates the hot limit
strictly to the left of u whenever u has not passed the free contact. -/
theorem floor_upper_line (hr : 0 < r) (hr1 : r < 1) (hu : 1 < u)
    (hc : u ≤ contact r) (ht : 0 < t) (h : t < u) :
    hotLimit r t < r + ((hotLimit r u - r) / (u-r)) * (t-r) := by
  have hru := sub_pos.mpr (hr1.trans hu)
  have hu0 := one_pos.trans hu
  have hd : logRise r * (u-r) ≤ u*r := by
    rw [contact, le_div_iff₀ (sub_pos.mpr (upper_theta_gt_one hr hr1))] at hc
    have ha := mul_le_mul_of_nonneg_right hc hr.le
    rw [mul_assoc, sub_mul, theta, div_mul_cancel₀ _ hr.ne'] at ha
    linarith only [ha]
  have hs : u*(t-r) ≤ ((t*u + logRise r * (t-u)) / u) * (u-r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu0]
    linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h.le)]
  have h₁ := mul_le_mul_of_nonneg_right hs (exp_pos (-logRise r / u)).le
  have h₂ := mul_lt_mul_of_pos_right (floor_upper_exp_tangent hr hr1 ht h) hru
  rw [← sub_lt_iff_lt_add', div_mul_eq_mul_div, lt_div_iff₀ hru, hotLimit, hotLimit]
  linarith only [h₁, h₂]

theorem floor_upper_slope (hr : 0 < r) (hr1 : r < 1) (hu : 1 < u)
    (hc : u ≤ contact r) :
    0 < (hotLimit r u - r) / (u-r) ∧ (hotLimit r u - r) / (u-r) < 1 := by
  have h := floor_upper_line hr hr1 hu hc one_pos hu
  have he : hotLimit r 1 = r := by
    rw [hotLimit, one_mul, div_one, upper_logRise_exp hr1, sub_sub_cancel]
  rw [he] at h
  constructor
  · exact pos_of_mul_pos_left ((lt_add_iff_pos_right _).mp h) (sub_nonneg.mpr hr1.le)
  rw [div_lt_one (sub_pos.mpr (hr1.trans hu))]
  exact sub_lt_sub_right (mul_lt_of_lt_one_right (one_pos.trans hu)
    (sub_lt_self _ (exp_pos _))) _

theorem floor_gain_contact (hr : 0 < r) (hr1 : r < 1) :
    floorGain r (contact r) = bound r := by
  obtain ⟨_, _, hs, hf, hg⟩ := contact_geometry r hr hr1
  have hd := sub_pos.mpr (hr1.trans hs)
  have hm : 1-r = receiver r * (contact r-r) := by linarith only [hf]
  have hh : receiver r * (hotLimit r (contact r)-r) = r * bound r := by linarith only [hg]
  rw [floorGain, hm]
  calc
    _ = receiver r * (hotLimit r (contact r)-r) / r := by
      field_simp
      ring
    _ = _ := by rw [hh, mul_div_cancel_left₀ _ hr.ne']

theorem floor_upper_gain_mono (hr : 0 < r) (hr1 : r < 1) (ht : 1 ≤ t)
    (h : t < u) (hc : u ≤ contact r) : floorGain r t < floorGain r u := by
  apply mul_lt_mul_of_pos_left _ (div_pos (sub_pos.mpr hr1) hr)
  rw [div_lt_iff₀ (sub_pos.mpr (hr1.trans_le ht)), sub_lt_iff_lt_add']
  exact floor_upper_line hr hr1 (ht.trans_lt h) hc (one_pos.trans_le ht) h

theorem floor_upper_improvement (hr : 0 < r) (hr1 : r < 1) (hu : 1 < u)
    (hc : u < contact r) : floorGain r u < bound r := by
  rw [← floor_gain_contact hr hr1]
  exact floor_upper_gain_mono hr hr1 hu.le hc le_rfl

/-- The same two caps on the donor side work for every slope in (0,1). -/
theorem floor_upper_donor (p : UnitHX) {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hw : 0 < w) (he : p.cold w = r) (hx : 0 ≤ x) (h : x ≤ w) :
    p.Q x < w*r + s*(x - w*r) := by
  have heq : p.Q w = w*r := by rw [UnitHX.Q, he]
  rcases h.eq_or_lt with ha | ha
  · subst x
    have hp : w*r < w := mul_lt_of_lt_one_right hw (he ▸ (p.cold_bounds hw).2)
    rw [heq]
    exact lt_add_of_pos_right _ (mul_pos hs (sub_pos.mpr hp))
  have hq : p.Q x < w*r := by
    have ht := p.tangent hw hx ha.ne
    have hn := mul_neg_of_pos_of_neg (p.g_bounds hw).1 (sub_neg.mpr ha)
    linarith only [heq, ht, hn]
  have hcap : p.Q x ≤ x := by
    rcases hx.eq_or_lt with hz | hp
    · subst x
      simp [UnitHX.Q]
    exact (mul_lt_of_lt_one_right hp (p.cold_bounds hp).2).le
  linarith only [mul_lt_mul_of_pos_left hq (sub_pos.mpr hs1),
    mul_le_mul_of_nonneg_left hcap hs.le]

theorem floor_upper_branch (p : UnitHX) (hr : 0 < r) (hr1 : r < 1) (hu : 1 < u)
    (hc : u ≤ contact r) (hw : 0 < w) (he : p.cold w = r) (hx : 0 ≤ x)
    (hm : 0 < x → floorRise r u ≤ p.cold x) :
    p.Q x < w*r + ((hotLimit r u - r)/(u-r)) * (x - w*r) := by
  rcases le_or_gt x w with h | h
  · obtain ⟨hs, hs1⟩ := floor_upper_slope hr hr1 hu hc
    exact floor_upper_donor p hs hs1 hw he hx h
  have ht := floor_upper_flow p hr hr1 hu hw he hm
  have hl := floor_upper_line hr hr1 hu hc (div_pos (hw.trans h) hw) ht
  refine (upper_hotLimit_strict p hw h he).trans ?_
  refine (mul_lt_mul_of_pos_left hl hw).trans_eq ?_
  rw [mul_add, mul_left_comm w ((hotLimit r u-r)/(u-r)), mul_sub, mul_div_cancel₀ _ hw.ne']

/-- Strict relative gain bound under a common minimum outlet for the open branches. -/
theorem floor_strict {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → UnitHX) (w x : ι → ℝ) (r u : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hu : 1 < u) (hc : u ≤ contact r)
    (hw : ∀ i, 0 < w i) (he : ∀ i, (P i).cold (w i) = r) (hf : feasible w x)
    (hm : ∀ i, 0 < x i → floorRise r u ≤ (P i).cold (x i)) :
    total P x / total P w - 1 < floorGain r u := by
  have hwq : total P w = (∑ i, w i) * r := by
    rw [total, sum_mul]
    exact sum_congr rfl (fun i _ => by rw [UnitHX.Q, he])
  have hp : 0 < total P w := by
    rw [hwq]
    exact mul_pos (sum_pos (fun i _ => hw i) univ_nonempty) hr
  let s := (hotLimit r u - r)/(u-r)
  have hb : total P x < ∑ i, (w i * r + s * (x i - w i * r)) :=
    sum_lt_sum_of_nonempty univ_nonempty
      (fun i _ => floor_upper_branch (P i) hr hr1 hu hc (hw i) (he i) (hf.2 i) (hm i))
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hf.1, ← sum_mul] at hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hp, hwq, floorGain]
  refine hb.trans_eq ?_
  change _ = ((1-r)/r * s + 1) * ((∑ i, w i)*r)
  field_simp
  ring

end Outlet.Extreme
