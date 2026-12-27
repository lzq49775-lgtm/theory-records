import OutletKernel

/-! Unit hot inlet, zero cold inlet. Fixed conductance k and fixed hot
capacity rate v. The variable w is the cold capacity rate. -/
noncomputable section
namespace Outlet
open Real Adjust Set Filter
open scoped Topology

structure UnitHX where
  v : ℝ
  k : ℝ
  hv : 0 < v
  hk : 0 < k

namespace UnitHX
variable (p : UnitHX) {w x : ℝ}

def b := p.k / p.v
def a (w : ℝ) := p.k * w⁻¹
def z (w : ℝ) := p.a w - p.b
def odds (w : ℝ) := p.a w * E (p.z w)
def cold (w : ℝ) := p.odds w / (1 + p.odds w)
def Q (w : ℝ) := w * p.cold w
def hot (w : ℝ) := 1 - p.Q w / p.v
def g (w : ℝ) := p.cold w ^ 2 * gain (p.z w)

theorem a_pos (hw : 0 < w) : 0 < p.a w := mul_pos p.hk (inv_pos.mpr hw)
theorem odds_pos (hw : 0 < w) : 0 < p.odds w := mul_pos (p.a_pos hw) (E_pos _)

theorem cold_bounds (hw : 0 < w) : 0 < p.cold w ∧ p.cold w < 1 := by
  have hp := p.odds_pos hw
  have hd := add_pos one_pos hp
  rw [cold, div_lt_iff₀ hd, one_mul]
  exact ⟨div_pos hp hd, lt_add_of_pos_left _ one_pos⟩

theorem z_physical (w : ℝ) : p.z w = p.k * (w⁻¹ - p.v⁻¹) := by
  rw [z, a, b, div_eq_mul_inv, mul_sub]

theorem Q_formula (hw : 0 < w) : p.Q w = p.k / (p.b + L (p.z w)) := by
  have hd : 0 < p.b + L (p.z w) :=
    add_pos (div_pos p.hk p.hv) (div_pos one_pos (E_pos _))
  have ho := add_pos one_pos (p.odds_pos hw)
  rw [eq_div_iff hd.ne', L_balance, ← add_assoc, show p.b + p.z w = p.a w by unfold z; ring]
  have he := E_pos (p.z w)
  unfold Q cold
  field_simp
  unfold odds a
  field_simp
  ring

theorem terminal_gaps (hw : 0 < w) : p.hot w = exp (p.z w) * (1-p.cold w) := by
  have hd := add_pos one_pos (p.odds_pos hw)
  have hv := p.hv
  have hl : exp (p.z w) = p.z w * E (p.z w) + 1 := by rw [E_equation]; ring
  rw [hot, Q, cold, hl]
  field_simp
  unfold odds
  generalize E (p.z w) = e
  unfold z a b
  field_simp
  ring

theorem Q_diff (hw : 0 < w) : HasDerivAt p.Q (p.g w) w := by
  let D := fun x => p.b + L (p.z x)
  have hd : 0 < D w := add_pos (div_pos p.hk p.hv) (div_pos one_pos (E_pos _))
  have hloc : p.Q =ᶠ[𝓝 w] fun x => p.k / D x := by
    filter_upwards [lt_mem_nhds hw] with x hx
    exact p.Q_formula hx
  have hz := ((hasDerivAt_inv hw.ne').const_mul p.k).sub_const p.b
  have hz' := ((L_diff (p.z w)).comp w hz).const_add p.b
  have he : p.cold w = p.k / D w / w :=
    (eq_div_iff hw.ne').mpr ((mul_comm _ _).trans (p.Q_formula hw))
  apply HasDerivAt.congr_of_eventuallyEq _ hloc
  convert (hasDerivAt_const w p.k).div hz' hd.ne' using 1
  rw [g, he]
  change _ = (0 * D w - p.k * (gain (p.z w) * (p.k * -(w ^ 2)⁻¹))) / D w ^ 2
  field_simp
  ring

theorem g_bounds (hw : 0 < w) : 0 < p.g w ∧ p.g w < p.cold w := by
  obtain ⟨hr,hu⟩ := p.cold_bounds hw
  obtain ⟨hp,hq⟩ := gain_bounds (p.z w)
  have ht := sq_pos_of_pos hr
  exact ⟨mul_pos ht hp, (mul_lt_of_lt_one_right ht hq).trans
    (by rw [sq]; exact mul_lt_of_lt_one_right hr hu)⟩

theorem cold_anti (hw : 0 < w) (h : w < x) : p.cold x < p.cold w := by
  have ha : p.a x < p.a w := by
    unfold a
    apply mul_lt_mul_of_pos_left _ p.hk
    simpa only [one_div] using one_div_lt_one_div_of_lt hw h
  have hz : p.z x < p.z w := sub_lt_sub_right ha _
  have ho : p.odds x < p.odds w :=
    (mul_lt_mul_of_pos_left (E_strict hz) (p.a_pos (hw.trans h))).trans
      (mul_lt_mul_of_pos_right ha (E_pos _))
  rw [cold, cold, div_lt_div_iff₀ (add_pos one_pos (p.odds_pos (hw.trans h)))
    (add_pos one_pos (p.odds_pos hw))]
  linarith only [ho]

theorem g_anti (hw : 0 < w) (h : w < x) : p.g x < p.g w := by
  have hr := p.cold_anti hw h
  have ha : p.a x < p.a w := by
    unfold a
    apply mul_lt_mul_of_pos_left _ p.hk
    simpa only [one_div] using one_div_lt_one_div_of_lt hw h
  have hz : p.z x < p.z w := sub_lt_sub_right ha _
  have ht := (p.cold_bounds (hw.trans h)).1
  have hs : p.cold x ^ 2 < p.cold w ^ 2 :=
    pow_lt_pow_left₀ hr ht.le (by norm_num)
  exact (mul_lt_mul_of_pos_right hs (gain_bounds _).1).trans
    (mul_lt_mul_of_pos_left (gain_strict hz) (sq_pos_of_pos (p.cold_bounds hw).1))

theorem tangent (hw : 0 < w) (hx : 0 ≤ x) (hne : x ≠ w) :
    p.Q x - p.Q w < p.g w * (x-w) := by
  rcases hx.eq_or_lt with h | hp
  · subst x
    unfold Q
    linarith only [mul_lt_mul_of_pos_left (p.g_bounds hw).2 hw]
  have hmean : ∀ {a b : ℝ}, 0 < a → a < b →
      ∃ y ∈ Ioo a b, p.g y = (p.Q b - p.Q a) / (b-a) := by
    intro a b ha hab
    apply exists_hasDerivAt_eq_slope p.Q p.g hab
    · exact fun y hy => (p.Q_diff (ha.trans_le hy.1)).continuousAt.continuousWithinAt
    · exact fun y hy => p.Q_diff (ha.trans hy.1)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨y, hy, he⟩ := hmean hp h
    have ht := p.g_anti (hp.trans hy.1) hy.2
    rw [he] at ht
    linarith only [(lt_div_iff₀ (sub_pos.mpr h)).mp ht]
  · obtain ⟨y, hy, he⟩ := hmean hw h
    have ht := p.g_anti hw hy.1
    rw [he] at ht
    exact (div_lt_iff₀ (sub_pos.mpr h)).mp ht

end UnitHX
end Outlet
