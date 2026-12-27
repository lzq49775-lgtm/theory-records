import ExtremeBase

/-! Two contact rates for the sharp recovery bound. -/
noncomputable section
namespace Outlet.Extreme
open Real

theorem contact_geometry (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    0 < receiver r ∧ receiver r < 1 ∧ 1 < contact r ∧
    receiver r * contact r + (1 - receiver r) * r = 1 ∧
    receiver r * hotLimit r (contact r) + (1 - receiver r)*r =
      r * (1 + bound r) := by
  have ha : 0 < 1-r := sub_pos.mpr hr1
  have hne : 1-r ≠ 1 := by linarith
  have h1 := log_lt_sub_one_of_pos ha hne
  have h2 := log_lt_sub_one_of_pos (inv_pos.mpr ha) (inv_ne_one.mpr hne)
  rw [Real.log_inv] at h2
  have hu : (1-r)*logRise r < r := by
    have h := mul_lt_mul_of_pos_left h2 ha
    rw [mul_sub, mul_inv_cancel₀ ha.ne'] at h
    unfold logRise
    linarith only [h]
  have hb : r < logRise r := by unfold logRise; linarith only [h1]
  have hb0 := lt_trans hr hb
  have he : theta r * r = logRise r := div_mul_cancel₀ _ hr.ne'
  have ht : 1 < theta r := by
    rw [theta, lt_div_iff₀ hr, one_mul]
    exact hb
  have hpos : 0 < theta r - 1 := sub_pos.mpr ht
  have hu' : (1-r)*theta r < 1 := by
    apply lt_of_mul_lt_mul_right _ hr.le
    rw [mul_assoc, he, one_mul]
    exact hu
  have hl : 0 < receiver r := div_pos (mul_pos ha hpos) hr
  have hl' : receiver r < 1 := by
    rw [receiver, div_lt_iff₀ hr, one_mul]
    linarith only [hu']
  have hs : 1 < contact r := by
    rw [contact, lt_div_iff₀ hpos, one_mul, ← he]
    linarith only [hu']
  have hm : receiver r * contact r = (1-r) * theta r := by
    rw [receiver, contact]
    field_simp
    rw [← he]
    ring
  have hk : receiver r * r = (1-r) * (theta r - 1) := div_mul_cancel₀ _ hr.ne'
  have hflow : receiver r * contact r + (1 - receiver r) * r = 1 := by
    rw [hm]
    linarith only [hk]
  refine ⟨hl,hl',hs,hflow,?_⟩
  have hc : -logRise r / contact r = 1-theta r := by
    rw [contact]
    field_simp
    ring
  rw [hotLimit, hc, ← mul_assoc, hm]
  have hgain : r * bound r = (1-r) * marginal r := by
    rw [bound]
    field_simp
  rw [mul_add, hgain, marginal]
  linarith only [hk]

end Outlet.Extreme
