import FloorCore
import Mathlib.Analysis.Convex.Deriv

/-!
Heat still recoverable as the cold flow increases. The hot capacity p.v and
conductance p.k stay fixed. The symbol v in residual_guarantee is a cold flow.
-/
noncomputable section
namespace Outlet.Extreme
open Adjust Filter Set
open scoped Topology

def residualCap (p : UnitHX) : ℝ := p.k / (p.b + L (-p.b))

theorem residual_denom (p : UnitHX) (z : ℝ) : 0 < p.b + L z :=
  add_pos (div_pos p.hk p.hv) (div_pos one_pos (E_pos _))

theorem residual_cap_pos (p : UnitHX) : 0 < residualCap p :=
  div_pos p.hk (residual_denom _ _)

/-- Standard single-stream effectiveness at fixed hot capacity. -/
theorem residual_capacity_formula (p : UnitHX) :
    residualCap p = p.v * (1 - Real.exp (-p.b)) := by
  have hb : p.b + L (-p.b) = 1 / E (-p.b) := by
    rw [L_balance, ← add_assoc, add_neg_cancel, zero_add]
  have he : 1 - Real.exp (-p.b) = p.b * E (-p.b) := by
    linarith only [E_equation (-p.b)]
  rw [residualCap, hb, he, one_div, div_inv_eq_mul, ← mul_assoc, UnitHX.b, mul_div_cancel₀ _ p.hv.ne']

/-- The comparison value is the limiting duty for this same exchanger. -/
theorem residual_limit (p : UnitHX) : Tendsto p.Q atTop (𝓝 (residualCap p)) := by
  have ha : Tendsto p.a atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul p.k)
  have hz : Tendsto p.z atTop (𝓝 (-p.b)) := by
    simpa only [zero_sub] using ha.sub_const p.b
  have hl : Tendsto (fun t => L (p.z t)) atTop (𝓝 (L (-p.b))) :=
    (L_diff (-p.b)).continuousAt.tendsto.comp hz
  have hq : Tendsto (fun t => p.k / (p.b + L (p.z t))) atTop (𝓝 (residualCap p)) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hl) (residual_denom p _).ne'
  apply hq.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (p.Q_formula ht).symm

theorem residual_z_lower (p : UnitHX) {t : ℝ} (ht : 0 < t) : -p.b < p.z t := by
  rw [UnitHX.z]
  linarith only [p.a_pos ht]

theorem residual_strict_cap (p : UnitHX) {x : ℝ} (hx : 0 ≤ x) :
    p.Q x < residualCap p := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [UnitHX.Q, zero_mul]
    exact residual_cap_pos p
  rw [p.Q_formula h, residualCap]
  exact div_lt_div_of_pos_left p.hk (residual_denom p _)
    (add_lt_add_left (limit_L_mono (residual_z_lower p h)) _)

/-- The heat shortfall divided by the outlet rise is a fixed positive
factor times a secant of L. Use multiplication to avoid a second quotient. -/
theorem residual_identity (p : UnitHX) {s : ℝ} (hs : 0 < s) :
    residualCap p - p.Q s = p.cold s * (residualCap p *
      ((L (p.z s) - L (-p.b)) / (p.z s - -p.b))) := by
  have hc : p.cold s = p.Q s / s := (mul_div_cancel_left₀ _ hs.ne').symm
  have hz : p.z s - -p.b = p.k / s := by
    rw [UnitHX.z, sub_neg_eq_add, sub_add_cancel, UnitHX.a, div_eq_mul_inv]
  have h₀ := residual_denom p (-p.b)
  have h₁ := residual_denom p (p.z s)
  have hk := p.hk
  rw [hc, p.Q_formula hs, residualCap, hz]
  field_simp
  ring

/-- Strict convexity follows from the previously verified derivative,
including the removable singularity at zero. -/
theorem residual_convex : StrictConvexOn ℝ univ L := by
  have hd : deriv L = gain := funext fun z => (L_diff z).deriv
  have hm : StrictMono (deriv L) := hd.symm ▸ gain_strict
  exact hm.strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun z => (L_diff z).continuousAt)

theorem residual_secant (p : UnitHX) {w v : ℝ} (hw : 0 < w) (hv : w < v) :
    (L (p.z v) - L (-p.b)) / (p.z v - -p.b) <
    (L (p.z w) - L (-p.b)) / (p.z w - -p.b) := by
  have hz : p.z v < p.z w := by
    apply sub_lt_sub_right
    apply mul_lt_mul_of_pos_left _ p.hk
    simpa only [one_div] using one_div_lt_one_div_of_lt hw hv
  exact residual_convex.secant_strict_mono (mem_univ _) (mem_univ _) (mem_univ _)
    (residual_z_lower p (hw.trans hv)).ne' (residual_z_lower p hw).ne' hz

theorem residual_contraction (p : UnitHX) {w v α : ℝ} (hw : 0 < w) (hv : w < v)
    (ha : 0 < α) (he : p.cold v = α * p.cold w) :
    residualCap p - p.Q v < α * (residualCap p - p.Q w) := by
  rw [residual_identity p (hw.trans hv), residual_identity p hw, he, mul_assoc α]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (residual_secant p hw hv) (residual_cap_pos p))
    (p.cold_bounds hw).1) ha

/-- Retain strictly more than 1-α of any positive increase in duty. -/
theorem residual_guarantee (p : UnitHX) (w v x α : ℝ) (hw : 0 < w) (hv : w < v)
    (hx : 0 ≤ x) (ha : 0 < α) (ha1 : α < 1) (he : p.cold v = α * p.cold w) :
    α * p.Q w + (1-α)*p.Q x < p.Q v := by
  have h := mul_lt_mul_of_pos_left (residual_strict_cap p hx) (sub_pos.mpr ha1)
  linarith only [h, residual_contraction p hw hv ha he]

end Outlet.Extreme
