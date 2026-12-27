import FixedDecay
import FixedRebalance

/-! Return to dimensional flow rates. The explicit fraction also applies
with unequal nominal rises by taking the smallest branchwise constant. -/
noncomputable section
namespace Outlet.Extreme
open Adjust Real Set

theorem fixed_residual_zero {s : ℝ} (hs : s ∈ Ioo 0 1) :
    fixedResidual s 0 = s * shareCoef s := by
  have hp := hs.1
  have hb := limit_log_pos hp hs.2
  rw [fixedResidual, L_zero, fixedT_base hs, zero_sub, neg_neg,share_coef_value hp hs.2]
  field_simp
  ring

theorem fixed_fraction_base {r m : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1) :
    portion r m = 1 - fixedResidual m 0 / fixedResidual r 0 := by
  have hr := hm.trans hl
  have h' := share_coef_ratio hr hr1 (div_pos hm hr) ((div_lt_one hr).mpr hl)
  rw [div_mul_cancel₀ _ hr.ne'] at h'
  rw [h', fixed_residual_zero ⟨hr,hr1⟩,fixed_residual_zero ⟨hm,hl.trans hr1⟩]
  have hp := share_coef_pos r
  field_simp

theorem fixed_fraction_bounds {r m : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1) :
    1-m/r < portion r m ∧ portion r m < 1 := by
  have hr := hm.trans hl
  have hu : logRise m < logRise r :=
    neg_lt_neg (log_lt_log (sub_pos.mpr hr1) (sub_lt_sub_left hl 1))
  have h : shareCoef m < shareCoef r := fixed_I_anti (neg_lt_neg hu)
  have h' := share_coef_ratio hr hr1 (div_pos hm hr) ((div_lt_one hr).mpr hl)
  rw [div_mul_cancel₀ _ hr.ne'] at h'
  have ha := div_pos hm hr
  rw [h',sub_lt_sub_iff_left,div_lt_iff₀ (share_coef_pos r)]
  exact ⟨mul_lt_mul_of_pos_left h ha, sub_lt_self _
    (div_pos (mul_pos ha (share_coef_pos m)) (share_coef_pos r))⟩

theorem fixed_inverse_unit (p : UnitHX) {w : ℝ} (hw : 0 < w) :
    fixedT (p.cold w) p.b = -p.z w := by
  apply fixedT_unique (p.cold_bounds hw)
  have h : p.cold w / (1-p.cold w) = p.odds w := by
    have hd := sub_pos.mpr (p.cold_bounds hw).2
    have h₁ := add_pos one_pos (p.odds_pos hw)
    rw [div_eq_iff hd.ne',UnitHX.cold]
    field_simp
  rw [h, UnitHX.odds,L,neg_neg, mul_assoc,mul_one_div, div_self (E_pos _).ne', mul_one,UnitHX.z]
  ring

theorem fixed_residual_unit (p : UnitHX) {w s : ℝ} (hw : 0 < w) (he : p.cold w = s) :
    fixedResidual s p.b = (residualCap p-p.Q w)/residualCap p := by
  have hk := p.hk
  have hl := fixed_L_pos p.b
  have hb : p.b + L (-p.b) = L p.b := by
    rw [L_balance (-p.b), ← add_assoc, add_neg_cancel, zero_add]
    rfl
  rw [← he, fixedResidual, fixed_inverse_unit p hw, UnitHX.z,sub_neg_eq_add,
    add_sub_cancel, UnitHX.a, UnitHX.Q, residualCap,hb]
  field_simp
  ring

theorem fixed_single (p : UnitHX) {m w x c : ℝ} (hm : 0 < m) (hl : m < p.cold w)
    (hw : 0 < w) (hx : 0 ≤ x) (hc : 0 < c) (hc' : c ≤ portion (p.cold w) m) :
    (1-c)*p.Q w + c*p.Q x < p.Q (equalFlow p m) := by
  have hr := p.cold_bounds hw
  have hm' : m ∈ Ioo 0 1 := ⟨hm,hl.trans hr.2⟩
  obtain ⟨hv,he⟩ := equal_flow_spec p hm'
  have h := fixed_contraction hm' hr hl (h := p.b) (div_pos p.hk p.hv)
  rw [fixed_residual_unit p hw rfl, fixed_residual_unit p hv he,
    div_div_div_cancel_right₀ (residual_cap_pos p).ne',
    div_lt_iff₀ (sub_pos.mpr (residual_strict_cap p hw.le))] at h
  rw [fixed_fraction_base hm hl hr.2] at hc'
  have hz := mul_le_mul_of_nonneg_right hc' (sub_pos.mpr (residual_strict_cap p hw.le)).le
  linarith only [hz,h,mul_lt_mul_of_pos_left (residual_strict_cap p hx) hc]


theorem fixed_weighted {ι : Type*} [Fintype ι] (P : ι → UnitHX)
    (w x m : ι → ℝ) {c : ℝ} (hw : ∀ i, 0 < w i) (hf : feasible w x)
    (hne : x ≠ w) (hm : ∀ i, 0 < m i) (hl : ∀ i, m i < (P i).cold (w i))
    (hc : 0 < c) (hc1 : c < 1) (hc' : ∀ i, c ≤ portion ((P i).cold (w i)) (m i)) :
    ∃ y, feasible w y ∧ (∀ i, 0 < y i) ∧ (∀ i, m i ≤ (P i).cold (y i)) ∧
      ∀ price : ι → ℝ, (∀ i, 0 < price i) →
        (1-c)*(∑ i, price i*(P i).Q (w i)) + c*(∑ i, price i*(P i).Q (x i)) <
          ∑ i, price i*(P i).Q (y i) := by
  let v := fun i => equalFlow (P i) (m i)
  have hv (i : ι) := equal_flow_spec (P i) (show m i ∈ Ioo 0 1 from
    ⟨hm i, (hl i).trans ((P i).cold_bounds (hw i)).2⟩)
  have hv' (i : ι) : w i < v i :=
    ((equal_cold_anti (P i)).lt_iff_lt (hv i).1 (hw i)).mp ((hv i).2.trans_lt (hl i))
  obtain ⟨y,hy,hp,hu,h⟩ := fixed_rebalance_weighted P w x v c hw hf hne hc hc1 hv'
    (fun i => fixed_single (P i) (hm i) (hl i) (hw i) (hf.2 i) hc (hc' i))
  exact ⟨y,hy,hp,fun i => (hv i).2.symm.trans_le
    ((equal_cold_anti (P i)).antitoneOn (hp i) (hv i).1 (hu i)),h⟩

theorem fixed_guarantee {ι : Type*} [Fintype ι] (P : ι → UnitHX)
    (w x : ι → ℝ) {r m : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1)
    (hw : ∀ i, 0 < w i) (hc : ∀ i, (P i).cold (w i) = r) (hf : feasible w x)
    (hne : x ≠ w) :
    ∃ y ∈ permitted P w m, (∀ i, 0 < y i) ∧
      portion r m * (total P x-total P w) < total P y-total P w := by
  obtain ⟨h₀,h₁⟩ := fixed_fraction_bounds hm hl hr1
  have hp := (sub_pos.mpr ((div_lt_one (hm.trans hl)).mpr hl)).trans h₀
  obtain ⟨y,hy,hy',hmy,h⟩ := fixed_weighted P w x (fun _ => m) hw hf hne (fun _ => hm)
    (fun i => hl.trans_eq (hc i).symm) hp h₁ (fun i => by rw [hc i])
  have ht := h (fun _ => 1) (fun _ => one_pos)
  simp only [one_mul] at ht
  exact ⟨y,⟨hy,fun i _ => hmy i⟩,hy',by unfold total; linarith only [ht]⟩

end Outlet.Extreme
