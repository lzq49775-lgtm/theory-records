import ExtremeBase

/-!
Finite exchangers realizing a fixed reference outlet. The same exchanger
works for every positive trial flow in each approximation theorem.
-/
noncomputable section
namespace Outlet.Extreme
open Real Adjust

theorem limit_log_pos {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : 0 < logRise r :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr hr1) (sub_lt_self _ hr))

theorem limit_odds {r : ℝ} (hr1 : r < 1) :
    exp (logRise r) - 1 = r/(1-r) := by
  rw [logRise, exp_neg, exp_log (sub_pos.mpr hr1)]
  have hd := (sub_pos.mpr hr1).ne'
  field_simp

/-- Realize the entire open range of the logarithm of the nominal gap ratio.
The two positive constants of the exchanger are fixed before flow changes. -/
theorem limit_realize (r w z : ℝ) (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (hz : z < logRise r) :
    ∃ p : UnitHX, p.cold w = r ∧ p.z w = z ∧ p.a w = r/(1-r)/E z := by
  let A := r/(1-r)/E z
  have hd := sub_pos.mpr hr1
  have ha : 0 < A := div_pos (div_pos hr hd) (E_pos z)
  have hb : 0 < A-z := by
    rw [sub_pos, show A = r/(1-r)/E z from rfl, lt_div_iff₀ (E_pos _),
      E_equation, ← limit_odds hr1]
    exact sub_lt_sub_right (exp_lt_exp.mpr hz) _
  have hk := mul_pos hw ha
  let p : UnitHX := ⟨w*A/(A-z), w*A, div_pos hk hb, hk⟩
  have ha' : p.a w = A := by
    change w*A*w⁻¹ = A
    field_simp
  have hb' : p.b = A-z := by
    change w*A / (w*A/(A-z)) = A-z
    exact div_div_cancel₀ hk.ne'
  have hz' : p.z w = z := by rw [UnitHX.z, ha', hb']; ring
  refine ⟨p, ?_, hz', ha'⟩
  have ho : p.odds w = r/(1-r) := by
    rw [UnitHX.odds, ha', hz']
    exact div_mul_cancel₀ _ (E_pos z).ne'
  rw [UnitHX.cold, div_eq_iff (add_pos one_pos (p.odds_pos hw)).ne', ho]
  field_simp

theorem limit_change (p : UnitHX) (w u : ℝ) :
    p.a (w*u) = p.a w / u := by
  unfold UnitHX.a
  rw [mul_inv, ← mul_assoc, ← div_eq_mul_inv]

/-- At the donor contact the new logarithmic gap ratio is exactly L(z).
In particular its sign is positive, even for very negative z. -/
theorem limit_donor_contact (p : UnitHX) {r w z : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (hz : p.z w = z) (ha : p.a w = r/(1-r)/E z) :
    p.z (w*r) = L z ∧ -z < p.odds (w*r) := by
  have hd := sub_pos.mpr hr1
  have he := E_pos z
  have hx : p.a (w*r) = p.a w + 1/E z := by
    rw [limit_change p w, ha]
    field_simp
    ring
  have hy : p.z (w*r) = L z := by
    rw [UnitHX.z, hx, L_balance]
    unfold UnitHX.z at hz
    linarith only [hz]
  have hl : 0 < L z := div_pos one_pos (E_pos _)
  have hE : 1 < E (L z) := by simpa [E] using E_strict hl
  refine ⟨hy, ?_⟩
  rw [UnitHX.odds, hy]
  apply lt_trans _ (lt_mul_of_one_lt_right (p.a_pos (mul_pos hw hr)) hE)
  rw [L_balance] at hl
  linarith only [hx, hl, p.a_pos hw]

/-- A single explicit choice of z controls both the shortfall at contact
and the entire hot capacity in excess of the nominal duty. -/
theorem limit_donor_choice (r w ε : ℝ) (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (he : 0 < ε) :
    ∃ p : UnitHX, p.cold w = r ∧ p.z w = -(w*r/ε) ∧
      w*r-ε < p.Q (w*r) ∧ p.v < w*r+ε := by
  have hx := mul_pos hw hr
  have hz := (neg_neg_of_pos (div_pos hx he)).trans (limit_log_pos hr hr1)
  obtain ⟨p,hc,hz',ha⟩ := limit_realize r w _ hr hr1 hw hz
  have ho := (limit_donor_contact p hr hr1 hw hz' ha).2
  rw [neg_neg, div_lt_iff₀ he] at ho
  refine ⟨p,hc,hz',?_,?_⟩
  · rw [UnitHX.Q, UnitHX.cold, ← mul_div_assoc, lt_div_iff₀ (add_pos one_pos (p.odds_pos hx))]
    linarith only [he, ho]
  · have hgap := p.terminal_gaps hw
    rw [UnitHX.hot, UnitHX.Q, hc, hz', exp_neg] at hgap
    have hv := p.hv
    have hp := exp_pos (w*r/ε)
    field_simp at hgap
    by_contra! h
    have hn : ε ≤ p.v - w*r := by linarith only [h]
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (w*r/ε)) (he.le.trans hn)
    have h₂ := mul_le_mul_of_nonneg_right hn (div_pos hx he).le
    rw [mul_div_cancel₀ _ he.ne'] at h₂
    linarith only [hgap, h₁, h₂, mul_pos hv hr]

theorem donor_approach (r w ε : ℝ) (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (he : 0 < ε) :
    ∃ p : UnitHX, p.cold w = r ∧ w*r-ε < p.Q (w*r) := by
  obtain ⟨p,hc,_,h,_⟩ := limit_donor_choice r w ε hr hr1 hw he
  exact ⟨p,hc,h⟩

/-- Uniform approximation of the two intersecting capacity bounds.
Below contact, the shortfall x - Q(x) is increasing. Above it, Q increases. -/
theorem donor_uniform (r w ε : ℝ) (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (he : 0 < ε) :
    ∃ p : UnitHX, p.cold w = r ∧
      ∀ u : ℝ, 0 < u → |p.Q (w*u) - w*min u r| < ε := by
  obtain ⟨p,hc,_,h,hv⟩ := limit_donor_choice r w ε hr hr1 hw he
  refine ⟨p,hc,?_⟩
  intro u hu
  have hx := mul_pos hw hu
  have hy := mul_pos hw hr
  rw [abs_lt, mul_min_of_nonneg _ _ hw.le]
  constructor
  · rcases lt_trichotomy (w*u) (w*r) with hl | hl | hl
    · rw [min_eq_left hl.le]
      have ht := p.tangent hx hy.le hl.ne'
      have hg := ((p.g_bounds hx).2.trans (p.cold_bounds hx).2)
      linarith only [h,ht,mul_lt_of_lt_one_left (sub_pos.mpr hl) hg]
    · rw [hl,min_self]
      linarith only [h]
    · rw [min_eq_right hl.le]
      have ht := p.tangent hx hy.le hl.ne
      linarith only [h,ht,mul_neg_of_pos_of_neg (p.g_bounds hx).1 (sub_neg.mpr hl)]
  · rcases le_total (w*u) (w*r) with hl | hl
    · rw [min_eq_left hl, UnitHX.Q]
      linarith only [he, mul_lt_of_lt_one_right hx (p.cold_bounds hx).2]
    · rw [min_eq_right hl]
      have hp : 0 < p.hot (w*u) := by
        rw [p.terminal_gaps hx]
        exact mul_pos (exp_pos _) (sub_pos.mpr (p.cold_bounds hx).2)
      have ht := (div_lt_one p.hv).mp (sub_pos.mp hp)
      linarith only [hv,ht]

theorem limit_L_mono : StrictMono L := by
  intro x y h
  exact one_div_lt_one_div_of_lt (E_pos _) (E_strict (neg_lt_neg h))

theorem limit_L_ge {x : ℝ} (hx : 0 < x) : 1 ≤ L x :=
  L_zero ▸ (limit_L_mono hx).le

/-- Compare with the exchanger of the same conductance and infinite hot
capacity. The bound is independent of the trial flow. -/
theorem limit_duty (p : UnitHX) {x : ℝ} (hx : 0 < x) :
    p.k / L (p.a x) / (1+p.b) ≤ p.Q x ∧ p.Q x ≤ p.k / L (p.a x) := by
  have hb : 0 < p.b := div_pos p.hk p.hv
  have hz : p.z x < p.a x := sub_lt_self _ hb
  have hd : 0 < p.b + L (p.z x) := add_pos hb (div_pos one_pos (E_pos _))
  have hl := limit_L_ge (p.a_pos hx)
  rw [p.Q_formula hx, div_div]
  constructor
  · apply div_le_div_of_nonneg_left p.hk.le hd
    linarith only [limit_L_mono hz, mul_le_mul_of_nonneg_right hl hb.le]
  · apply div_le_div_of_nonneg_left p.hk.le (one_pos.trans_le hl)
    have h := one_div_lt_one_div_of_lt (E_pos _) (E_strict hz)
    rw [L_balance, L_balance]
    unfold UnitHX.z at *
    linarith only [h]

theorem limit_identity {u : ℝ} (hu : 0 < u) (A : ℝ) :
    A / L (A/u) = u * (1 - exp (-A/u)) := by
  rw [L, div_eq_mul_inv, one_div, inv_inv, neg_div]
  have h := congrArg (u * ·) (E_equation (-(A/u)))
  dsimp only at h
  rw [← mul_assoc, mul_neg, mul_div_cancel₀ _ hu.ne'] at h
  linarith only [h]

/-- Error at fixed positive conductance ratio b = K/v. Here the
dimensionless conductance A = K/w lies in (logRise r, logRise r + b). -/
theorem limit_receiver_error (p : UnitHX) {r w u : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w) (hu : 0 < u)
    (hz : p.z w < logRise r) (ha : p.a w = r/(1-r)/E (p.z w)) :
    w*hotLimit r u - w*logRise r*p.b ≤ p.Q (w*u) ∧
    p.Q (w*u) ≤ w*hotLimit r u + w*p.b := by
  have hB := limit_log_pos hr hr1
  have hb : 0 < p.b := div_pos p.hk p.hv
  have hA : logRise r < p.a w := by
    rw [ha, lt_div_iff₀ (E_pos _), ← limit_odds hr1, ← E_equation]
    exact mul_lt_mul_of_pos_left (E_strict hz) hB
  have hL := limit_L_ge (div_pos hB hu)
  have he : hotLimit r u = logRise r / L (logRise r / u) :=
    (limit_identity hu _).symm
  have h₁ : hotLimit r u ≤ p.a w / L (p.a w / u) := by
    rw [limit_identity hu, hotLimit]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hA.le) hu.le)) _) hu.le
  have h₂ : p.a w / L (p.a w / u) ≤ hotLimit r u + p.b := by
    rw [he]
    apply le_trans (div_le_div_of_nonneg_left (p.a_pos hw).le (one_pos.trans_le hL)
      (limit_L_mono (div_lt_div_of_pos_right hA hu)).le)
    rw [← sub_le_iff_le_add', ← sub_div]
    exact (div_le_self (sub_nonneg.mpr hA.le) hL).trans (by
      unfold UnitHX.z at hz
      linarith only [hz])
  have hk : p.k = w * p.a w := by unfold UnitHX.a; field_simp
  obtain ⟨lo,hi⟩ := limit_duty p (mul_pos hw hu)
  rw [limit_change, hk, mul_div_assoc] at lo hi
  refine ⟨le_trans ?_ lo, hi.trans ?_⟩
  · rw [le_div_iff₀ (add_pos one_pos hb)]
    have hl := mul_le_mul_of_nonneg_left (he.le.trans (div_le_self hB.le hL)) hw.le
    linarith only [mul_le_mul_of_nonneg_right hl hb.le,
      mul_nonneg (mul_pos hw hB).le (sq_nonneg p.b), mul_le_mul_of_nonneg_left h₁ hw.le]
  · simpa only [mul_add] using mul_le_mul_of_nonneg_left h₂ hw.le


/-- At nonnegative z this explicit estimate replaces a continuity argument
at the missing endpoint z = logRise r. -/
theorem limit_receiver_b (p : UnitHX) {r w : ℝ}
    (hr1 : r < 1) (hz : 0 < p.z w) (ha : p.a w = r/(1-r)/E (p.z w)) :
    p.b < (logRise r - p.z w) * exp (logRise r) := by
  have hb : 0 < p.b := div_pos p.hk p.hv
  have hE : 1 < E (p.z w) := by simpa [E] using E_strict hz
  have hd : p.b * E (p.z w) = exp (logRise r) - exp (p.z w) := by
    have h := (eq_div_iff (E_pos (p.z w)).ne').mp ha
    rw [← limit_odds hr1] at h
    have h' := E_equation (p.z w)
    unfold UnitHX.z at *
    linarith only [h,h']
  apply (lt_mul_of_one_lt_right hb hE).trans_le
  rw [hd]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (p.z w - logRise r))
    (exp_pos (logRise r)).le
  rw [← exp_add, sub_add_cancel] at h
  linarith only [h]

/-- Uniform in every positive trial-flow multiplier u, including arbitrarily
large overloads. Neither selected parameter depends on u. -/
theorem receiver_uniform (r w ε : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hw : 0 < w) (he : 0 < ε) :
    ∃ p : UnitHX, p.cold w = r ∧
      ∀ u : ℝ, 0 < u → |p.Q (w*u) - w*hotLimit r u| < ε := by
  have hB := limit_log_pos hr hr1
  have ht := exp_pos (logRise r)
  have hm := add_pos hw (mul_pos hw hB)
  have hd := div_pos (div_pos he hm) ht
  obtain ⟨z,hz,hzB⟩ := exists_between (max_lt hB (sub_lt_self (logRise r) hd))
  obtain ⟨hz0,hδ⟩ := max_lt_iff.mp hz
  obtain ⟨p,hc,hz',ha⟩ := limit_realize r w z hr hr1 hw hzB
  rw [← hz'] at ha hz0 hzB hδ
  have hc' := limit_receiver_b p hr1 hz0 ha
  have hsmall : p.b * (w + w*logRise r) < ε := by
    rw [← lt_div_iff₀ hm]
    exact hc'.trans ((lt_div_iff₀ ht).mp (by linarith only [hδ]))
  have hb : 0 < p.b := div_pos p.hk p.hv
  refine ⟨p,hc,?_⟩
  intro u hu
  obtain ⟨h₁,h₂⟩ := limit_receiver_error p hr hr1 hw hu hzB ha
  rw [abs_lt]
  constructor
  · linarith only [h₁,hsmall,mul_pos hw hb]
  · linarith only [h₂,hsmall,mul_pos (mul_pos hw hB) hb]

theorem receiver_approach (r w u ε : ℝ) (hr : 0 < r) (hr1 : r < 1) (hw : 0 < w)
    (hu : 1 < u) (he : 0 < ε) :
    ∃ p : UnitHX, p.cold w = r ∧ w*hotLimit r u-ε < p.Q (w*u) := by
  obtain ⟨p,hc,ha⟩ := receiver_uniform r w ε hr hr1 hw he
  exact ⟨p,hc,by linarith only [(abs_lt.mp (ha u (one_pos.trans hu))).1]⟩
end Outlet.Extreme
