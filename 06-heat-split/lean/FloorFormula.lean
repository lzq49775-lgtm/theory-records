import FloorReach
import ExtremeFinal

/-! Convert a prescribed minimum outlet m (0 < m < r) to an upper bound
on the relative receiving rate and select the binding contact. -/
noncomputable section
namespace Outlet.Extreme
open Set Real

def allowedRate (r m : ℝ) := min (contact r) (logRise r / logRise m)
def allowedGain (r m : ℝ) := floorGain r (allowedRate r m)
def threshold (r : ℝ) := floorRise r (contact r)

theorem cap_coordinates {r m : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1) :
    1 < logRise r / logRise m ∧ floorRise r (logRise r / logRise m) = m := by
  have hp := limit_log_pos hm (hl.trans hr1)
  have hb := limit_log_pos (hm.trans hl) hr1
  have hlt : logRise m < logRise r :=
    neg_lt_neg (log_lt_log (sub_pos.mpr hr1) (sub_lt_sub_left hl 1))
  refine ⟨(one_lt_div hp).mpr hlt,?_⟩
  have he : -logRise r / (logRise r / logRise m) = -logRise m := by field_simp; ring
  rw [floorRise,he,upper_logRise_exp (hl.trans hr1),sub_sub_cancel]

theorem cap_location {r m : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1) :
    1 < allowedRate r m ∧ allowedRate r m ≤ contact r ∧ m ≤ floorRise r (allowedRate r m) := by
  have hr := hm.trans hl
  obtain ⟨hu,he⟩ := cap_coordinates hm hl hr1
  have hc := (contact_geometry r hr hr1).2.2.1
  refine ⟨lt_min hc hu,min_le_left _ _,?_⟩
  have ht := lt_min hc hu
  rcases (min_le_right (contact r) (logRise r / logRise m)).eq_or_lt with h|h
  · unfold allowedRate
    rw [h, he]
  · exact he.ge.trans (floor_upper_anti hr hr1 (one_pos.trans ht) h).le

theorem floor_threshold_iff {r m : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1) :
    m ≤ threshold r ↔ contact r ≤ logRise r/logRise m := by
  have hr := hm.trans hl
  have hc := (contact_geometry r hr hr1).2.2.1
  obtain ⟨hu,he⟩ := cap_coordinates hm hl hr1
  constructor
  · intro h
    by_contra! hn
    exact not_le_of_gt (floor_upper_anti hr hr1 (one_pos.trans hu) hn) (he.symm ▸ h)
  · rintro h
    rcases h.eq_or_lt with e|l
    · unfold threshold
      rw [e,he]
    · exact he.ge.trans (floor_upper_anti hr hr1 (one_pos.trans hc) l).le

theorem floor_cases {r m : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1) :
    (m ≤ threshold r → allowedGain r m = bound r) ∧
    (threshold r < m → allowedGain r m < bound r) := by
  have hr := hm.trans hl
  have he := floor_threshold_iff hm hl hr1
  constructor
  · intro h
    rw [allowedGain,allowedRate,min_eq_left (he.mp h),floor_gain_contact hr hr1]
  · intro h
    have hlt := lt_of_not_ge (fun k => not_le_of_gt h (he.mpr k))
    have ht := (cap_coordinates hm hl hr1).1
    rw [allowedGain,allowedRate,min_eq_right hlt.le,← floor_gain_contact hr hr1]
    exact floor_upper_gain_mono hr hr1 ht.le hlt le_rfl

theorem floor_gain_upper {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → UnitHX) (w x : ι → ℝ) {r m : ℝ}
    (hm : 0 < m) (hl : m < r) (hr1 : r < 1)
    (hw : ∀ i, 0 < w i) (he : ∀ i, (P i).cold (w i) = r)
    (hf : x ∈ permitted P w m) :
    total P x / total P w - 1 < allowedGain r m := by
  have hr := hm.trans hl
  rcases le_or_gt m (threshold r) with h|h
  · rw [(floor_cases hm hl hr1).1 h]
    exact strict_upper P w x r hr hr1 hw he hf.1
  · have ht := lt_of_not_ge (fun k => not_le_of_gt h ((floor_threshold_iff hm hl hr1).mpr k))
    obtain ⟨hu,hc⟩ := cap_coordinates hm hl hr1
    rw [allowedGain,allowedRate,min_eq_right ht.le]
    apply floor_strict P w x r _ hr hr1 hu ht.le hw he hf.1
    rw [hc]
    exact hf.2

end Outlet.Extreme
