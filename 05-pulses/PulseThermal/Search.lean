import PulseThermal.Physical

/-! The two scalar searches have no secondary local maxima. For the lower
envelope one maximizes the chord deficit ratio. For the upper envelope one
maximizes the power response along the ordered family of matching pairs. -/

noncomputable section
open Set
namespace PulseThermal

def ratio (p d x : ℝ) := (1 + (d - 1) * x - kernel d x) / (x ^ p - x)

theorem ratio_no_valley {p d a b c : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    min (ratio p d a) (ratio p d c) < ratio p d b := by
  by_contra! h
  let q := ratio p d b
  let F := residual p d 1 1 (d - 1 + q) (-q)
  have h0 : F 0 = 0 := by simp [F, residual, plane, kernel_zero hd.1, Real.zero_rpow hp.1.ne']
  have h1 : F 1 = 0 := by simp [F, residual, plane]; ring
  have he (x : ℝ) (hx : x ∈ OpenUnit) : F x = (q - ratio p d x) * (x ^ p - x) := by
    have hpos := sub_pos.mpr (Real.self_lt_rpow_of_lt_one hx.1 hx.2 hp.2)
    rw [sub_mul, ratio, div_mul_cancel₀ _ hpos.ne']
    unfold F residual plane
    ring
  have hb : F b = 0 := by
    rw [he b ⟨ha.trans hab, hbc.trans hc⟩, show q = ratio p d b by rfl, sub_self, zero_mul]
  have hle (x : ℝ) (hx : x ∈ OpenUnit) (hxq : q ≤ ratio p d x) : F x ≤ 0 := by
    rw [he x hx]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxq)
      (sub_nonneg.mpr (Real.self_lt_rpow_of_lt_one hx.1 hx.2 hp.2).le)
  have hA := hle a ⟨ha, hab.trans (hbc.trans hc)⟩ (h.trans (min_le_left _ _))
  have hC := hle c ⟨ha.trans (hab.trans hbc), hc⟩ (h.trans (min_le_right _ _))
  exact no_alternating_residual hp hd 1 (d - 1 + q) (-q) le_rfl ha hab hbc hc le_rfl
    (hA.trans h0.ge) (hA.trans hb.ge) (hC.trans hb.ge) (hC.trans h1.ge)

theorem triple_peak {p d t m n : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (ht : t ∈ OpenUnit) (μ : Law) (hμ : Fits μ p m n)
    (hs : ∀ x, Active μ x → x = 0 ∨ x = t ∨ x = 1) :
    μ.peak d = 1 + (d - 1) * m - (n - m) * ratio p d t := by
  let q := ratio p d t
  let P := plane p 1 (d - 1 + q) (-q)
  have hpt : kernel d t = P t := by
    have hc : q * (t ^ p - t) = 1 + (d - 1) * t - kernel d t :=
      div_mul_cancel₀ _ (sub_pos.mpr (Real.self_lt_rpow_of_lt_one ht.1 ht.2 hp.2)).ne'
    unfold P plane
    linarith only [hc]
  have he (x : ℝ) (hx : Active μ x) : kernel d x = P x := by
    rcases hs x hx with rfl | rfl | rfl
    · simp [P, plane, kernel_zero hd.1, Real.zero_rpow hp.1.ne']
    · exact hpt
    · simp [P, plane]; ring
  calc
    _ = μ.avg P := by
      unfold Law.peak Law.avg
      apply Finset.sum_congr rfl
      intro i _
      rcases (μ.positive i).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [he _ ⟨i, h0, rfl⟩]
    _ = _ := by
      unfold P
      rw [Law.avg_plane, hμ.1, hμ.2]
      unfold q
      ring

def sec (f : ℝ → ℝ) (a b : ℝ) := (f b - f a) / (b - a)

theorem sec_plane {p A B C a b : ℝ} (h : a < b) :
    sec (plane p A B C) a b = B + C * sec (fun x => x ^ p) a b := by
  have hn := (sub_pos.mpr h).ne'
  unfold sec plane
  field_simp
  ring

theorem sec_power {p x y z : ℝ} (hp : p ∈ OpenUnit) (hx : 0 ≤ x) (hxy : x < y)
    (hyz : y < z) (hz : z ≤ 1) :
    sec (fun t => t ^ p) y z < sec (fun t => t ^ p) x y := by
  have h : StrictConcaveOn ℝ UnitSeg (fun t : ℝ => t ^ p) := by
    apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
      (Real.continuous_rpow_const hp.1.le).continuousOn
    rw [interior_Icc]
    intro u hu v hv huv
    rw [(power_deriv p hu).deriv, (power_deriv p hv).deriv]
    exact slopeP_anti hp hu hv huv
  exact h.slope_anti_adjacent ⟨hx, (hxy.trans hyz).le.trans hz⟩
    ⟨hx.trans (hxy.trans hyz).le, hz⟩ hxy hyz

theorem three_plane {p x y z : ℝ} (hp : p ∈ OpenUnit) (f : ℝ → ℝ) (hx : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) (hz : z ≤ 1) :
    ∃ A B C, plane p A B C x = f x ∧ plane p A B C y = f y ∧ plane p A B C z = f z := by
  let g := fun t : ℝ => t ^ p
  let C := (sec f x y - sec f y z) / (sec g x y - sec g y z)
  let B := sec f x y - C * sec g x y
  let A := f y - B * y - C * y ^ p
  let P := plane p A B C
  have he : C * (sec g x y - sec g y z) = sec f x y - sec f y z :=
    div_mul_cancel₀ _ (sub_pos.mpr (sec_power hp hx hxy hyz hz)).ne'
  have h1 : sec P x y = sec f x y := by
    change sec (plane p A B C) x y = _
    rw [sec_plane hxy]
    exact sub_add_cancel _ _
  have h2 : sec P y z = sec f y z := by
    change sec (plane p A B C) y z = _
    rw [sec_plane hyz]
    change B + C * sec g y z = _
    unfold B
    linarith only [he]
  have h0 : P y = f y := by unfold P plane A; ring
  have hl := (div_left_inj' (sub_pos.mpr hxy).ne').mp h1
  have hr := (div_left_inj' (sub_pos.mpr hyz).ne').mp h2
  exact ⟨A, B, C, show P x = f x by linarith only [hl, h0], h0,
    show P z = f z by linarith only [hr, h0]⟩

/-- On either side of two common contacts, the plane with the larger power
coefficient lies below the other. -/
theorem compare_planes {p A B C D E F x y z : ℝ} (hp : p ∈ OpenUnit)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1) (hcf : C ≤ F)
    (hy : plane p A B C y = plane p D E F y) :
    (plane p A B C z = plane p D E F z → plane p D E F x ≤ plane p A B C x) ∧
    (plane p A B C x = plane p D E F x → plane p D E F z ≤ plane p A B C z) := by
  have hs : sec (plane p D E F) y z - sec (plane p A B C) y z ≤
      sec (plane p D E F) x y - sec (plane p A B C) x y := by
    rw [sec_plane hyz, sec_plane hyz, sec_plane hxy, sec_plane hxy]
    linarith only [mul_nonneg (sub_nonneg.mpr hcf) (sub_nonneg.mpr (sec_power hp hx hxy hyz hz).le)]
  unfold sec at hs
  rw [hy] at hs
  constructor
  · intro h
    rw [h, sub_self, sub_nonneg, div_le_div_iff_of_pos_right (sub_pos.mpr hxy)] at hs
    linarith only [hs]
  · intro h
    rw [h, sub_self, sub_nonpos, div_le_div_iff_of_pos_right (sub_pos.mpr hyz)] at hs
    linarith only [hs]

end PulseThermal
