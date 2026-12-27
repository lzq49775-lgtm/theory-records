import FloorFormula

/-! Worst-case protection is approached by an explicit finite pair. -/
noncomputable section
namespace Outlet.Extreme
open Real Set

def portion (r m : ℝ) : ℝ :=
  (m * (logRise r / logRise m) - r) / (logRise r - r)


theorem share_cap (p : UnitHX) {r m w x : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1)
    (hw : 0 < w) (he : p.cold w = r) (hx : 0 ≤ x) (hu : x ≤ equalFlow p m) :
    p.Q x < w * (m * (logRise r / logRise m)) := by
  obtain ⟨hp,hc⟩ := equal_flow_spec p (show m ∈ Ioo 0 1 from ⟨hm,hl.trans hr1⟩)
  obtain ⟨ht,hf⟩ := cap_coordinates hm hl hr1
  have h := floor_upper_flow p (hm.trans hl) hr1 ht hw he
    (x := equalFlow p m) (fun _ => by rw [hf,hc])
  have hq : p.Q x ≤ p.Q (equalFlow p m) := by
    rcases hu.eq_or_lt with h₁ | h₁
    · exact (congrArg p.Q h₁).le
    linarith only [p.tangent hp hx h₁.ne,
      mul_neg_of_pos_of_neg (p.g_bounds hp).1 (sub_neg.mpr h₁)]
  apply hq.trans_lt
  rw [UnitHX.Q,hc]
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hw).mp h) hm]

theorem share_rate {r m c : ℝ} (hr : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (h : portion r m < c) :
    ∃ t, 1 < t ∧ m * (logRise r / logRise m) - r < c * (hotLimit r t - r) := by
  have hb : 0 < logRise r := limit_log_pos hr hr1
  have hl : r < logRise r := (one_lt_div hr).mp (upper_theta_gt_one hr hr1)
  let g := c * (logRise r - r) - (m * (logRise r / logRise m) - r)
  have hg : 0 < g := sub_pos.mpr ((div_lt_iff₀ (sub_pos.mpr hl)).mp h)
  let t := c*(logRise r)^2/g + 2
  have ht : 1 < t := by
    have hp : 0 < c*(logRise r)^2/g := by positivity
    exact show 1 < c*(logRise r)^2/g + 2 by linarith
  have ht' := one_pos.trans ht
  have hgap : c * (logRise r)^2 < g * (t+logRise r) := by
    rw [mul_comm g,← div_lt_iff₀ hg]
    exact show c*(logRise r)^2/g < c*(logRise r)^2/g + 2 + logRise r by linarith
  have hex : exp (-logRise r / t) ≤ t / (t+logRise r) := by
    rw [neg_div,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (add_pos ht' hb)]
    have ha := mul_le_mul_of_nonneg_right (add_one_le_exp (logRise r / t)) ht'.le
    rw [add_mul,div_mul_cancel₀ _ ht'.ne'] at ha
    linarith only [ha]
  have hlow : logRise r - (logRise r)^2/(t+logRise r) ≤ hotLimit r t := by
    unfold hotLimit
    apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hex 1) ht'.le)
    apply le_of_eq
    have htb := add_pos ht' hb
    field_simp
    ring
  have hg' : c*((logRise r)^2/(t+logRise r)) < g := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (add_pos ht' hb)).mpr hgap
  dsimp [g] at hg'
  exact ⟨t,ht,by linarith only [hg',mul_le_mul_of_nonneg_left hlow hc.le]⟩

theorem share_donor (p : UnitHX) {r w δ : ℝ} (hr : 0 < r) (hw : 0 < w) (he : 0 < δ)
    (ha : ∀ u : ℝ, 0 < u → |p.Q (w*u) - w*min u r| < δ) {x : ℝ} (hx : 0 ≤ x) :
    p.Q x < w * r + δ := by
  rcases hx.eq_or_lt with hz | hp
  · rw [← hz,UnitHX.Q,zero_mul]
    exact add_pos (mul_pos hw hr) he
  have h := (abs_lt.mp (ha (x/w) (div_pos hp hw))).2
  rw [mul_div_cancel₀ _ hw.ne'] at h
  linarith only [h,mul_le_mul_of_nonneg_left (min_le_right (x/w) r) hw.le]


theorem share_example {r m c : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1)
    (hc : 0 < c) (h : portion r m < c) :
    ∃ (P : Bool → UnitHX) (w x : Bool → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, (P i).cold (w i) = r) ∧ feasible w x ∧ (∀ i, 0 < x i) ∧
      total P w < total P x ∧
      ∀ y ∈ permitted P w m, total P y - total P w < c * (total P x - total P w) := by
  have hr := hm.trans hl
  obtain ⟨t,ht,ht'⟩ := share_rate hr hr1 hc h
  let a := (1-r)/(t-r)
  have hs := sub_pos.mpr (hr1.trans ht)
  have ha : 0 < a := div_pos (sub_pos.mpr hr1) hs
  have hb : 0 < 1-a := by
    rw [sub_pos,show a = (1-r)/(t-r) by rfl,div_lt_one hs]
    linarith
  have hf : a*t+(1-a)*r = 1 := by
    dsimp [a]
    field_simp
    ring
  let δ := a*(c*(hotLimit r t-r)-(m*(logRise r/logRise m)-r))/(2+2*c)
  have he : 0 < δ := div_pos (mul_pos ha (sub_pos.mpr ht')) (by positivity)
  have hδ : δ*(2+2*c) = a*(c*(hotLimit r t-r)-(m*(logRise r/logRise m)-r)) :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨D,hd,hD⟩ := donor_uniform r (1-a) δ hr hr1 hb he
  obtain ⟨R,hc',hR⟩ := receiver_approach r a t δ hr hr1 ha ht he
  let P := fun i : Bool => if i then R else D
  let w := fun i : Bool => if i then a else 1-a
  let x := fun i : Bool => if i then a*t else (1-a)*r
  have hw : ∀ i, 0 < w i := by intro i; cases i; exact hb; exact ha
  have hx : ∀ i, 0 < x i := by
    intro i
    cases i
    · exact mul_pos hb hr
    · exact mul_pos ha (one_pos.trans ht)
  have hs' : ∑ i, w i = 1 := by
    rw [Fintype.sum_bool]
    change a+(1-a) = 1
    ring
  have hwr : ∀ i, (P i).cold (w i) = r := by intro i; cases i; exact hd; exact hc'
  have hwv := common_total P w r hs' hwr
  have hgain : a*(hotLimit r t-r)-2*δ < total P x - r := by
    rw [total, Fintype.sum_bool]
    change _ < R.Q (a*t)+D.Q ((1-a)*r)-r
    have hD' := (abs_lt.mp (hD r hr)).1
    rw [min_self] at hD'
    linarith only [hD',hR]
  have hall : ∀ y ∈ permitted P w m, total P y - total P w < c*(total P x - total P w) := by
    intro y hy
    have hmax := (rate_cap P y (show m ∈ Ioo 0 1 from ⟨hm,hl.trans hr1⟩)).mp hy.2 true
    have h₁ := share_cap R hm hl hr1 ha hc' (hy.1.2 true) hmax
    have h₂ := share_donor D hr hb he hD (hy.1.2 false)
    rw [hwv, total, Fintype.sum_bool]
    change R.Q (y true) + D.Q (y false) - r < c*(total P x - r)
    linarith only [h₁,h₂,hδ,mul_lt_mul_of_pos_left hgain hc,he]
  refine ⟨P,w,x,hw,hs',hwr,⟨?_,fun i => (hx i).le⟩,hx,?_,hall⟩
  · rw [hs', Fintype.sum_bool]
    exact hf
  · have hw' : w ∈ permitted P w m :=
      ⟨⟨rfl,fun i => (hw i).le⟩,fun i _ => (hwr i).symm ▸ hl.le⟩
    have h₀ := hall w hw'
    rw [sub_self] at h₀
    exact sub_pos.mp (pos_of_mul_pos_right h₀ hc.le)

end Outlet.Extreme
