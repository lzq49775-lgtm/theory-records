import OutletBranch

/-! Compare two fixed exchangers at equal cold outlet. -/
noncomputable section
namespace Outlet.UnitHX
open Real Adjust

variable {p q : UnitHX} {w x : ℝ}

theorem g_lt_iff_z (hw : 0 < w) (hc : p.cold w = q.cold x) :
    p.g w < q.g x ↔ p.z w < q.z x := by
  rw [g, g, ← hc, mul_lt_mul_left (sq_pos_of_pos (p.cold_bounds hw).1),
    gain_strict.lt_iff_lt]

theorem g_lt_iff_hot (hw : 0 < w) (hx : 0 < x) (hc : p.cold w = q.cold x) :
    p.g w < q.g x ↔ p.hot w < q.hot x := by
  rw [g_lt_iff_z hw hc, p.terminal_gaps hw, q.terminal_gaps hx, ← hc,
    mul_lt_mul_right (sub_pos.mpr (p.cold_bounds hw).2), exp_lt_exp]

theorem odds_eq (hw : 0 < w) (hx : 0 < x) (hc : p.cold w = q.cold x) :
    p.odds w = q.odds x := by
  rw [cold, cold, div_eq_div_iff (add_pos one_pos (p.odds_pos hw)).ne'
    (add_pos one_pos (q.odds_pos hx)).ne'] at hc
  linarith only [hc]

theorem a_le (hw : 0 < w) (hx : 0 < x) (hc : p.cold w = q.cold x)
    (hz : p.z w ≤ q.z x) : q.a x ≤ p.a w := by
  by_contra! h
  have hh : p.odds w < q.odds x :=
    (mul_lt_mul_of_pos_right h (E_pos _)).trans_le
      (mul_le_mul_of_nonneg_left (E_strict.monotone hz) (q.a_pos hx).le)
  exact hh.ne (odds_eq hw hx hc)

theorem g_lt_iff_b (hw : 0 < w) (hx : 0 < x) (hc : p.cold w = q.cold x) :
    p.g w < q.g x ↔ q.b < p.b := by
  rw [g_lt_iff_z hw hc]
  constructor
  · intro hz
    have ha := a_le hw hx hc hz.le
    unfold z at hz
    linarith only [ha,hz]
  · intro hb
    by_contra! hz
    have ha := a_le hx hw hc.symm hz
    unfold z at hz
    linarith only [ha,hz,hb]

theorem g_eq_iff_hot (hw : 0 < w) (hx : 0 < x) (hc : p.cold w = q.cold x) :
    p.g w = q.g x ↔ p.hot w = q.hot x := by
  have h := g_lt_iff_hot hw hx hc
  have h' := g_lt_iff_hot hx hw hc.symm
  constructor <;> intro he <;> apply le_antisymm <;> apply le_of_not_gt
  · exact fun ha => he.symm.not_lt (h'.mpr ha)
  · exact fun ha => he.not_lt (h.mpr ha)
  · exact fun ha => he.symm.not_lt (h'.mp ha)
  · exact fun ha => he.not_lt (h.mp ha)

theorem g_eq_iff_b (hw : 0 < w) (hx : 0 < x) (hc : p.cold w = q.cold x) :
    p.g w = q.g x ↔ p.b = q.b := by
  have h := g_lt_iff_b hw hx hc
  have h' := g_lt_iff_b hx hw hc.symm
  constructor <;> intro he <;> apply le_antisymm <;> apply le_of_not_gt
  · exact fun ha => he.not_lt (h.mpr ha)
  · exact fun ha => he.symm.not_lt (h'.mpr ha)
  · exact fun ha => he.not_lt (h'.mp ha)
  · exact fun ha => he.symm.not_lt (h.mp ha)

end Outlet.UnitHX
