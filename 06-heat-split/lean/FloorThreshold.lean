import FloorFormula

/-! Threshold at the unrestricted maximizer. The proof uses only
the elementary exponential estimates of ExtremeExp and interval algebra. -/
noncomputable section
namespace Outlet.Extreme
open Set Real

def retained (r : ℝ) := threshold r / r

theorem threshold_identity {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    threshold r = 1 - 1 / exp (theta r - 1) := by
  have ht := sub_pos.mpr (upper_theta_gt_one hr hr1)
  have hb := limit_log_pos hr hr1
  have he : -logRise r / contact r = -(theta r - 1) := by
    unfold contact
    field_simp
    ring
  rw [threshold,floorRise,he,exp_neg,one_div]

theorem retention_band {b : ℝ} (hl : 1.274510419457473674464 < b)
    (hu : b < 1.274510419457473674465) :
    0.74478356750640376064 < retained (1-exp (-b)) ∧
    retained (1-exp (-b)) < 0.74478356750640376065 := by
  have ha : 0.2795678056801732678056869 < exp (-b) ∧
      exp (-b) < 0.2795678056801732678059670 := by
    apply shift_exp_band exp_rise_center ⟨neg_le_neg hu.le, neg_le_neg hl.le⟩ <;> norm_num
  let t := b/(1-exp (-b))
  have ht : 1.7690914280430823502038141 < t ∧ t < 1.7690914280430823502058901 := by
    apply theta_band ha ⟨hl.le,hu.le⟩ <;> norm_num
  have he : 2.1578048419100709515165865 < exp (t-1) ∧
      exp (t-1) < 2.1578048419100709515210665 := by
    apply shift_exp_band exp_delta_center
      ⟨sub_le_sub_right ht.1.le 1, sub_le_sub_right ht.2.le 1⟩ <;> norm_num
  have h1 := one_div_lt_one_div_of_lt (by norm_num) he.1
  have h2 := one_div_lt_one_div_of_lt (exp_pos _) he.2
  have hr := rise_pos_of_b (lt_trans (by norm_num) hl)
  have hr1 := sub_lt_self (1:ℝ) (exp_pos (-b))
  have eq : theta (1-exp (-b)) = t := by
    simp only [theta, logRise, sub_sub_cancel, log_exp, neg_neg, t]
  rw [retained,threshold_identity hr hr1,eq,lt_div_iff₀ hr,div_lt_iff₀ hr]
  constructor <;> linarith only [ha.1,ha.2,h1,h2]

theorem threshold_at_peak :
    ∃ r : ℝ, 0.720432194319826732194 < r ∧ r < 0.720432194319826732195 ∧
      0.74478356750640376064 < retained r ∧ retained r < 0.74478356750640376065 ∧
      0.06990551024253262762 < bound r ∧ bound r < 0.06990551024253262763 ∧
      ∀ z : ℝ, 0 < z → z < 1 → z ≠ r → bound z < bound r := by
  obtain ⟨b,hl,hu,hz,_⟩ := global_peak 1.274510419457473674464 1.274510419457473674465
    (by norm_num) (by norm_num) critical_positive critical_negative
  obtain ⟨a,c,d,e⟩ := critical_window hl hu
  obtain ⟨g,h⟩ := retention_band hl hu
  exact ⟨1-exp (-b),a,c,g,h,d,e,peak_of_critical_r (lt_trans (by norm_num) hl) hz⟩

theorem permitted_le {r α : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ha : 0 < α) (ha1 : α < 1) : allowedGain r (α*r) ≤ bound r := by
  have hm := mul_pos ha hr
  have hmr := mul_lt_of_lt_one_left hr ha1
  rcases le_or_gt (α*r) (threshold r) with h|h
  · exact ((floor_cases hm hmr hr1).1 h).le
  · exact ((floor_cases hm hmr hr1).2 h).le

theorem allowed_continuous {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ContinuousOn (fun r => allowedGain r (α*r)) (Ioo 0 1) := by
  intro r hr
  have hp := hr.1
  have h1 := hr.2
  have hm := mul_pos ha hp
  have hmr := mul_lt_of_lt_one_left hp ha1
  have hl : ContinuousAt logRise r := by
    unfold logRise
    exact ((continuousAt_const.sub continuousAt_id).log (sub_pos.mpr h1).ne').neg
  have hlm : ContinuousAt (fun z => logRise (α*z)) r := by
    unfold logRise
    apply ContinuousAt.neg
    apply ContinuousAt.log
    · fun_prop
    · exact (sub_pos.mpr (hmr.trans h1)).ne'
  have hc : ContinuousAt contact r := by
    apply hl.div _ (sub_pos.mpr (upper_theta_gt_one hp h1)).ne'
    exact (hl.div continuousAt_id hp.ne').sub continuousAt_const
  have hu : ContinuousAt (fun z => allowedRate z (α*z)) r :=
    hc.min (hl.div hlm (limit_log_pos hm (hmr.trans h1)).ne')
  have hx := (cap_location hm hmr h1).1
  have hu0 := (one_pos.trans hx).ne'
  have hd := (sub_pos.mpr (h1.trans hx)).ne'
  have hf : ContinuousAt (fun z => hotLimit z (allowedRate z (α*z))) r :=
    hu.mul (continuousAt_const.sub ((hl.neg.div hu hu0).rexp))
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id hp.ne').mul
    ((hf.sub continuousAt_id).div (hu.sub continuousAt_id) hd)


/-- Above the threshold the drop is uniform over all initial temperatures.
The strictly positive gap is not just a pointwise loss of attainability. -/
theorem floor_uniform_drop {b α : ℝ} (hl : 1 < b) (hh : b < 2)
    (hz : critical b = 0) (ha : 0 < α) (ha1 : α < 1)
    (ht : retained (1-exp (-b)) < α) :
    ∃ k : ℝ, k < bound (1-exp (-b)) ∧
      ∀ z : ℝ, 0 < z → z < 1 → allowedGain z (α*z) ≤ k := by
  let r : ℝ → ℝ := fun t => 1-exp (-t)
  let g := fun t => allowedGain (r t) (α*r t)
  let f := fun t => bound (r t)
  have hb := one_pos.trans hl
  have hm := peak_of_critical hb hz
  have hr (x : ℝ) (h : 0 < x) : r x ∈ Ioo 0 1 :=
    ⟨rise_pos_of_b h,sub_lt_self _ (exp_pos _)⟩
  have hg (t : ℝ) (h : 0 < t) : g t ≤ f t := permitted_le (hr t h).1 (hr t h).2 ha ha1
  have hc : ContinuousOn g (Icc 1 2) := by
    have hs : Continuous r := by unfold r; fun_prop
    apply (allowed_continuous ha ha1).comp hs.continuousOn
    exact fun t h => hr t (one_pos.trans_le h.1)
  have hne : (Icc (1:ℝ) 2).Nonempty := ⟨b,hl.le,hh.le⟩
  obtain ⟨z,hz',hgmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hsmall : g z < f b := by
    by_cases he : z = b
    · subst z
      have h := hr b hb
      have ht' : threshold (r b) < α*r b := (div_lt_iff₀ h.1).mp ht
      exact (floor_cases (mul_pos ha h.1) (mul_lt_of_lt_one_left h.1 ha1) h.2).2 ht'
    · have hp := one_pos.trans_le hz'.1
      exact lt_of_le_of_lt (hg z hp) (hm z hp he)
  have h1 : f 1 < f b := hm 1 one_pos hl.ne
  have h2 : f 2 < f b := hm 2 (by norm_num) hh.ne'
  refine ⟨max (g z) (max (f 1) (f 2)),max_lt hsmall (max_lt h1 h2),?_⟩
  intro x x0 x1
  let t := logRise x
  have hp : 0 < t := limit_log_pos x0 x1
  have he : r t = x := by
    unfold r t
    rw [upper_logRise_exp x1,sub_sub_cancel]
  suffices g t ≤ max (g z) (max (f 1) (f 2)) by
    unfold g at this
    rwa [he] at this
  obtain ⟨left,right⟩ := peak_sides hb hz
  rcases le_or_gt t 1 with h|h
  · have hf : f t ≤ f 1 :=
      left.monotoneOn ⟨hp,h.trans hl.le⟩ ⟨one_pos,hl.le⟩ h
    exact (hg t hp).trans (hf.trans ((le_max_left _ _).trans (le_max_right _ _)))
  rcases le_or_gt t 2 with a|a
  · have hu : g t ≤ g z := hgmax ⟨h.le,a⟩
    exact hu.trans (le_max_left _ _)
  have hf : f t ≤ f 2 := right.antitoneOn (mem_Ici.mpr hh.le)
    (mem_Ici.mpr (hh.le.trans a.le)) a.le
  exact (hg t hp).trans (hf.trans ((le_max_right _ _).trans (le_max_right _ _)))

end Outlet.Extreme
