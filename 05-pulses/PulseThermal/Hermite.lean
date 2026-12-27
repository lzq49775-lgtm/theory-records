import PulseThermal.Curvature

/-! Comparison with a plane in (x,x^p). Only interior differentiability
is used. The same sign argument also limits the number of contact points
in the transition regime where the two fixed principal pairs need not work. -/

noncomputable section
open Set
namespace PulseThermal

structure Jet (f g h : ℝ → ℝ) : Prop where
  cont : ContinuousOn f UnitSeg
  d1 : ∀ x ∈ OpenUnit, HasDerivAt f (g x) x
  d2 : ∀ x ∈ OpenUnit, HasDerivAt g (h x) x

namespace Jet
variable {f g h : ℝ → ℝ}

theorem decreasing (j : Jet f g h) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh : f b ≤ f a) : ∃ z ∈ Ioo a b, g z ≤ 0 :=
  witness_le hab (j.cont.mono (Icc_subset_Icc ha hb))
    (fun _ hx => j.d1 _ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩) hh

theorem increasing (j : Jet f g h) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hh : f a ≤ f b) : ∃ z ∈ Ioo a b, 0 ≤ g z :=
  witness_ge hab (j.cont.mono (Icc_subset_Icc ha hb))
    (fun _ hx => j.d1 _ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩) hh

theorem fall (j : Jet f g h) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hh : g b ≤ g a) : ∃ z ∈ Ioo a b, h z ≤ 0 :=
  witness_le hab
    (fun _ hx => (j.d2 _ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩).continuousAt.continuousWithinAt)
    (fun _ hx => j.d2 _ ⟨ha.trans hx.1, hx.2.trans hb⟩) hh

theorem rise (j : Jet f g h) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hh : g a ≤ g b) : ∃ z ∈ Ioo a b, 0 ≤ h z :=
  witness_ge hab
    (fun _ hx => (j.d2 _ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩).continuousAt.continuousWithinAt)
    (fun _ hx => j.d2 _ ⟨ha.trans hx.1, hx.2.trans hb⟩) hh

theorem no_dip (j : Jet f g h) (hd : Down h) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1)
    (h1 : 0 ≤ g a) (h2 : g b ≤ 0) (h3 : 0 ≤ g c) : False := by
  obtain ⟨x, hx, hx0⟩ := j.fall ha hab (hbc.trans hc) (h2.trans h1)
  obtain ⟨y, hy, hy0⟩ := j.rise (ha.trans hab) hbc hc (h2.trans h3)
  exact hd ⟨ha.trans hx.1, hx.2.trans (hbc.trans hc)⟩
    ⟨(ha.trans hab).trans hy.1, hy.2.trans hc⟩ (hx.2.trans hy.1) hx0 hy0

theorem left_contact (j : Jet f g h) (hd : Down h) {t : ℝ} (ht : t ∈ OpenUnit)
    (h0 : f 0 = 0) (ht0 : f t = 0) (ht1 : g t = 0) {x : ℝ} (hx : x ∈ UnitSeg)
    (hx0 : x ≠ 0) (hxt : x ≠ t) : f x < 0 := by
  by_contra! h
  rcases lt_or_gt_of_ne hxt with hlt | hgt
  · obtain ⟨a, ha, ha0⟩ := j.increasing le_rfl (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hx.2 (h0.le.trans h)
    obtain ⟨b, hb, hb0⟩ := j.decreasing hx.1 hlt ht.2.le (ht0.le.trans h)
    exact j.no_dip hd ha.1 (ha.2.trans hb.1) hb.2 ht.2 ha0 hb0 ht1.ge
  · obtain ⟨a, ha, ha0⟩ := j.increasing le_rfl ht.1 ht.2.le (h0.le.trans ht0.ge)
    obtain ⟨b, hb, hb0⟩ := j.increasing ht.1.le hgt hx.2 (ht0.le.trans h)
    exact j.no_dip hd ha.1 ha.2 hb.1 (hb.2.trans_le hx.2) ha0 ht1.le hb0

theorem right_contact (j : Jet f g h) (hd : Down h) {t : ℝ} (ht : t ∈ OpenUnit)
    (h1 : f 1 = 0) (ht0 : f t = 0) (ht1 : g t = 0) {x : ℝ} (hx : x ∈ UnitSeg)
    (hx1 : x ≠ 1) (hxt : x ≠ t) : 0 < f x := by
  by_contra! h
  rcases lt_or_gt_of_ne hxt with hlt | hgt
  · obtain ⟨a, ha, ha0⟩ := j.increasing hx.1 hlt ht.2.le (h.trans ht0.ge)
    obtain ⟨b, hb, hb0⟩ := j.increasing ht.1.le ht.2 le_rfl (ht0.le.trans h1.ge)
    exact j.no_dip hd (hx.1.trans_lt ha.1) ha.2 hb.1 hb.2 ha0 ht1.le hb0
  · obtain ⟨a, ha, ha0⟩ := j.decreasing ht.1.le hgt hx.2 (h.trans ht0.ge)
    obtain ⟨b, hb, hb0⟩ := j.increasing hx.1 (lt_of_le_of_ne hx.2 hx1) le_rfl (h.trans h1.ge)
    exact j.no_dip hd ht.1 ha.1 (ha.2.trans hb.1) hb.2 ht1.ge ha0 hb0

theorem left_nonpos (j : Jet f g h) (hd : Down h) {t : ℝ} (ht : t ∈ OpenUnit)
    (h0 : f 0 = 0) (ht0 : f t = 0) (ht1 : g t = 0) {x : ℝ} (hx : x ∈ UnitSeg) : f x ≤ 0 := by
  by_cases ha : x = 0
  · exact ha.symm ▸ h0.le
  by_cases hb : x = t
  · exact hb.symm ▸ ht0.le
  exact (j.left_contact hd ht h0 ht0 ht1 hx ha hb).le

theorem right_nonneg (j : Jet f g h) (hd : Down h) {t : ℝ} (ht : t ∈ OpenUnit)
    (h1 : f 1 = 0) (ht0 : f t = 0) (ht1 : g t = 0) {x : ℝ} (hx : x ∈ UnitSeg) : 0 ≤ f x := by
  by_cases ha : x = 1
  · exact ha.symm ▸ h1.ge
  by_cases hb : x = t
  · exact hb.symm ▸ ht0.ge
  exact (j.right_contact hd ht h1 ht0 ht1 hx ha hb).le

/-- A derivative sign sequence (-,+,-,+) is impossible if the second
derivative cannot be nonnegative, nonpositive, nonnegative in this order. -/
theorem no_alternation (j : Jet f g h)
    (hh : ∀ ⦃a b c : ℝ⦄, 0 < a → a < b → b < c → c < 1 → 0 ≤ h a → h b ≤ 0 → 0 ≤ h c → False)
    {a b c d e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (he : e ≤ 1) (h1 : f b ≤ f a) (h2 : f b ≤ f c) (h3 : f d ≤ f c) (h4 : f d ≤ f e) : False := by
  obtain ⟨u, hu, hu0⟩ := j.decreasing ha hab (by linarith) h1
  obtain ⟨v, hv, hv0⟩ := j.increasing (by linarith) hbc (by linarith) h2
  obtain ⟨w, hw, hw0⟩ := j.decreasing (by linarith) hcd (by linarith) h3
  obtain ⟨z, hz, hz0⟩ := j.increasing (by linarith) hde he h4
  have hup := ha.trans_lt hu.1
  have huv := hu.2.trans hv.1
  have hvw := hv.2.trans hw.1
  have hwz := hw.2.trans hz.1
  have hzo := hz.2.trans_le he
  obtain ⟨r, hr, hr0⟩ := j.rise hup huv (hvw.trans (hwz.trans hzo)) (hu0.trans hv0)
  obtain ⟨s, hs, hs0⟩ := j.fall (hup.trans huv) hvw (hwz.trans hzo) (hw0.trans hv0)
  obtain ⟨t, ht, ht0⟩ := j.rise (hup.trans (huv.trans hvw)) hwz hzo (hw0.trans hz0)
  exact hh (hup.trans hr.1) (hr.2.trans hs.1) (hs.2.trans ht.1) (ht.2.trans hzo) hr0 hs0 ht0

end Jet

/-- A plane in the coordinates of the calibration observations. -/
def plane (p A B C x : ℝ) := A + B * x + C * x ^ p

def residual (p d s A B C x : ℝ) := s * kernel d x - plane p A B C x
def residual1 (p d s B C x : ℝ) := s * slopeK d x - (B + C * slopeP p x)
def residual2 (p d s C x : ℝ) := x ^ (p - 2) * (s * Q p d x - C * (p * (p - 1)))

theorem residual_jet {p d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) (s A B C : ℝ) :
    Jet (residual p d s A B C) (residual1 p d s B C) (residual2 p d s C) := by
  constructor
  · exact ((continuous_const.mul (continuous_kernel hd.1)).sub
      ((continuous_const.add (continuous_const.mul continuous_id')).add
        (continuous_const.mul (Real.continuous_rpow_const hp.1.le)))).continuousOn
  · intro x hx
    convert (((kernel_deriv d hx).const_mul s).sub
      ((((hasDerivAt_id' x).const_mul B).const_add A).add ((power_deriv p hx).const_mul C))) using 1
    unfold residual1
    ring
  · intro x hx
    convert (((slopeK_deriv p d hx).const_mul s).sub
      (((slopeP_deriv p hx).const_mul C).const_add B)) using 1
    unfold residual2
    ring

theorem residual_down {p d s : ℝ} (C : ℝ)
    (hq : StrictAntiOn (fun x => s * Q p d x) OpenUnit) : Down (residual2 p d s C) := by
  intro x y hx hy hxy h1 h2
  have h3 : s * Q p d x ≤ C * (p * (p - 1)) := le_of_not_gt fun h =>
    not_lt_of_ge h1 (mul_pos (Real.rpow_pos_of_pos hx.1 _) (sub_pos.mpr h))
  have h4 : C * (p * (p - 1)) ≤ s * Q p d y := le_of_not_gt fun h =>
    not_lt_of_ge h2 (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy.1 _) (sub_neg.mpr h))
  exact not_lt_of_ge (h3.trans h4) (hq hx hy hxy)

theorem no_alternating_residual {p d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (A B C : ℝ) {a b c u v : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (hcu : c < u) (huv : u < v) (hv : v ≤ 1)
    (h1 : residual p d 1 A B C b ≤ residual p d 1 A B C a)
    (h2 : residual p d 1 A B C b ≤ residual p d 1 A B C c)
    (h3 : residual p d 1 A B C u ≤ residual p d 1 A B C c)
    (h4 : residual p d 1 A B C u ≤ residual p d 1 A B C v) : False := by
  refine (residual_jet hp hd 1 A B C).no_alternation ?_ ha hab hbc hcu huv hv h1 h2 h3 h4
  intro x y z hx hxy hyz hz hx0 hy0 hz0
  simp only [residual2, one_mul] at hx0 hy0 hz0
  have hxl : C * (p * (p - 1)) ≤ Q p d x := le_of_not_gt fun h =>
    not_lt_of_ge hx0 (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx _) (sub_neg.mpr h))
  have hzl : C * (p * (p - 1)) ≤ Q p d z := le_of_not_gt fun h =>
    not_lt_of_ge hz0 (mul_neg_of_pos_of_neg
      (Real.rpow_pos_of_pos (hx.trans (hxy.trans hyz)) _) (sub_neg.mpr h))
  have hh := (le_min hxl hzl).trans_lt (Q_no_valley hp hd hx hxy hyz hz)
  exact not_lt_of_ge hy0 (mul_pos (Real.rpow_pos_of_pos (hx.trans hxy) _) (sub_pos.mpr hh))

end PulseThermal
