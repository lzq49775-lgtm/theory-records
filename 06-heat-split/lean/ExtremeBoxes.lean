import ExtremeExp
import ExtremeBase

/-! Interval extensions. Moving an exponential bracket uses the tangent
inequality in both directions. Decimal limits are inputs to kernel checks. -/
namespace Outlet.Extreme
open Real

theorem shift_exp_band {x y a b l h c d : ℝ} (hx : l < exp x ∧ exp x < h)
    (hy : a ≤ y ∧ y ≤ b) (hl : 0 < 1+a-x) (hu : 0 < 1+x-b)
    (hc : c ≤ (1+a-x)*l) (hd : h ≤ (1+x-b)*d) : c < exp y ∧ exp y < d := by
  constructor
  · calc
      c ≤ (1+a-x)*l := hc
      _ < (1+a-x)*exp x := mul_lt_mul_of_pos_left hx.1 hl
      _ ≤ exp (y-x)*exp x := mul_le_mul_of_nonneg_right
        (by linarith only [hy.1, Real.add_one_le_exp (y-x)]) (exp_pos _).le
      _ = exp y := by rw [← exp_add, sub_add_cancel]
  · apply lt_of_mul_lt_mul_left _ hu.le
    calc
      (1+x-b)*exp y ≤ exp (x-y)*exp y := mul_le_mul_of_nonneg_right
        (by linarith only [hy.2, Real.add_one_le_exp (x-y)]) (exp_pos _).le
      _ = exp x := by rw [← exp_add, sub_add_cancel]
      _ < h := hx.2
      _ ≤ (1+x-b)*d := hd

theorem theta_band {a b l h s t u v : ℝ}
    (ha : l < a ∧ a < h) (hb : s ≤ b ∧ b ≤ t)
    (hh : h < 1) (hu : 0 < u) (hv : 0 < v)
    (hl : u*(1-l) ≤ s) (hr : t ≤ v*(1-h)) :
    u < b/(1-a) ∧ b/(1-a) < v := by
  have hp := sub_pos.mpr (ha.2.trans hh)
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  exact ⟨lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_left ha.1 _) hu)
      (hl.trans hb.1), lt_of_le_of_lt (hb.2.trans hr)
        (mul_lt_mul_of_pos_left (sub_lt_sub_left ha.2 _) hv)⟩

theorem sign_band {a t l h u v x y : ℝ}
    (ha : l < a ∧ a < h) (ht : u < t ∧ t < v)
    (he : x < exp (t-1) ∧ exp (t-1) < y)
    (hl : 0 < l) (hu : 1 < u) (hp : h*v < 1) :
    (u-1)*(1-h*v)-(y-u) < (t-1)*(1-a*t)-(exp (t-1)-t) ∧
    (t-1)*(1-a*t)-(exp (t-1)-t) < (v-1)*(1-l*u)-(x-v) := by
  have ha0 := hl.trans ha.1
  have hu0 := lt_trans one_pos hu
  have ht0 := hu0.trans ht.1
  have la := mul_le_mul ha.1.le ht.1.le hu0.le ha0.le
  have ua := mul_le_mul ha.2.le ht.2.le ht0.le (ha0.trans ha.2).le
  have lt₁ := mul_le_mul (sub_le_sub_right ht.1.le 1) (sub_le_sub_left ua 1)
    (sub_nonneg.mpr hp.le) (sub_nonneg.mpr (hu.trans ht.1).le)
  have lt₂ := mul_le_mul (sub_le_sub_right ht.2.le 1) (sub_le_sub_left la 1)
    (sub_nonneg.mpr (ua.trans hp.le)) (sub_nonneg.mpr (hu.trans (ht.1.trans ht.2)).le)
  constructor <;> linarith only [lt₁,lt₂,ht.1,ht.2,he.1,he.2]


theorem gain_band {a t l h u v x y : ℝ}
    (ha : l < a ∧ a < h) (ht : u < t ∧ t < v)
    (he : x < exp (t-1) ∧ exp (t-1) < y)
    (hl : 0 < l) (hh : h < 1) (hu : 0 < u) (hv : v < x) :
    l/(1-l)*(1-v/x) ≤ a/(1-a)*(1-t*exp (1-t)) ∧
    a/(1-a)*(1-t*exp (1-t)) ≤ h/(1-h)*(1-u/y) := by
  have hp := hl.trans ha.1
  have hq := hp.trans ha.2
  have ht0 := hu.trans ht.1
  have hx := (ht0.trans ht.2).trans hv
  have A : l/(1-l) ≤ a/(1-a) := div_le_div₀ hp.le ha.1.le
    (sub_pos.mpr (ha.2.trans hh)) (sub_le_sub_left ha.1.le _)
  have B : a/(1-a) ≤ h/(1-h) := div_le_div₀ hq.le ha.2.le
    (sub_pos.mpr hh) (sub_le_sub_left ha.2.le _)
  have D : u/y ≤ t/exp (t-1) :=
    div_le_div₀ ht0.le ht.1.le (exp_pos _) he.2.le
  have E : t/exp (t-1) ≤ v/x :=
    div_le_div₀ (ht0.trans ht.2).le ht.2.le hx he.1.le
  have W : v/x ≤ 1 := (div_le_iff₀ hx).mpr (by simpa using hv.le)
  rw [show 1-t = -(t-1) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact ⟨mul_le_mul A (sub_le_sub_left E _) (sub_nonneg.mpr W)
      (div_pos hp (sub_pos.mpr (ha.2.trans hh))).le,
    mul_le_mul B (sub_le_sub_left D _) (sub_nonneg.mpr (E.trans W))
      (div_pos hq (sub_pos.mpr hh)).le⟩

end Outlet.Extreme
