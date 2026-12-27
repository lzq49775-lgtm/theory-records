import PulseThermal.Search

/-! Strict quasiconcavity of the upper-envelope objective. -/

noncomputable section
namespace PulseThermal

structure Chord (p m n : ℝ) where
  l : ℝ
  u : ℝ
  w : ℝ
  hl : 0 ≤ l
  hlm : l < m
  hmu : m < u
  hu : u ≤ 1
  hw : w ∈ OpenUnit
  first : blend w l u = m
  second : blend w (l^p) (u^p) = n

namespace Chord
variable {p m n d : ℝ}

def value (v : Chord p m n) (d : ℝ) := blend v.w (kernel d v.l) (kernel d v.u)

theorem balance (v : Chord p m n) (A B C : ℝ) :
    blend v.w (residual p d 1 A B C v.l) (residual p d 1 A B C v.u) =
    v.value d - (A + B*m + C*n) := by
  have h1 := v.first
  have h2 := v.second
  unfold blend at h1 h2
  unfold value residual plane blend
  linear_combination -B * h1 - C * h2

theorem balance_nonneg (v c : Chord p m n) {A B C : ℝ}
    (hl : residual p d 1 A B C c.l = 0) (hu : residual p d 1 A B C c.u = 0)
    (he : c.value d ≤ v.value d) :
    0 ≤ blend v.w (residual p d 1 A B C v.l) (residual p d 1 A B C v.u) := by
  have hh := c.balance (d := d) A B C
  rw [hl, hu, blend_self] at hh
  rw [v.balance]
  linarith only [hh, he]

theorem left_nonneg (v c : Chord p m n) {A B C : ℝ}
    (hl : residual p d 1 A B C c.l = 0) (hu : residual p d 1 A B C c.u = 0)
    (he : c.value d ≤ v.value d) (hz : residual p d 1 A B C v.u = 0) :
    0 ≤ residual p d 1 A B C v.l := by
  have hh := v.balance_nonneg c hl hu he
  rw [blend, hz, mul_zero, add_zero] at hh
  exact nonneg_of_mul_nonneg_right hh (sub_pos.mpr v.hw.2)

theorem right_nonneg (v c : Chord p m n) {A B C : ℝ}
    (hl : residual p d 1 A B C c.l = 0) (hu : residual p d 1 A B C c.u = 0)
    (he : c.value d ≤ v.value d) (hz : residual p d 1 A B C v.l = 0) :
    0 ≤ residual p d 1 A B C v.u := by
  have hh := v.balance_nonneg c hl hu he
  rw [blend, hz, mul_zero, zero_add] at hh
  exact nonneg_of_mul_nonneg_right hh v.hw.1

/-- If the left node increases, so must the right node. A chord nested
strictly inside another cannot have the same fractional moment. -/
theorem ordered {p : ℝ} (hp : p ∈ OpenUnit) {a b : Chord p m n} (hl : a.l < b.l) :
    a.u < b.u := by
  by_contra! hu
  let g := fun x : ℝ => x ^ p
  let S := sec g a.l a.u
  let L (x : ℝ) := a.l ^ p + S * (x - a.l)
  have hal := a.hlm.trans a.hmu
  have heu : L a.u = a.u ^ p := by
    unfold L S sec g
    rw [div_mul_cancel₀ _ (sub_pos.mpr hal).ne']
    ring
  have hei (x : ℝ) (hx : a.l < x) (hx' : x < a.u) : L x < x ^ p := by
    have hc := sec_power hp a.hl hx hx' a.hu
    unfold sec at hc
    rw [div_lt_div_iff₀ (sub_pos.mpr hx') (sub_pos.mpr hx)] at hc
    unfold L S sec g
    rw [← lt_sub_iff_add_lt', div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr hal)]
    linarith only [hc]
  have slope (v : Chord p m n) : blend v.w (L v.l) (L v.u) = L m := by
    have h := v.first
    unfold L blend
    unfold blend at h
    linear_combination S * h
  have ha := slope a
  rw [heu, show L a.l = a.l ^ p by simp [L], a.second] at ha
  have h1 := hei b.l hl (b.hlm.trans a.hmu)
  have h2 : L b.u ≤ b.u ^ p := by
    rcases hu.eq_or_lt with he | he
    · rw [he, heu]
    exact (hei b.u (a.hlm.trans b.hmu) he).le
  have hm : blend b.w (L b.l) (L b.u) < blend b.w (b.l ^ p) (b.u ^ p) :=
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 (sub_pos.mpr b.hw.2))
      (mul_le_mul_of_nonneg_left h2 b.hw.1.le)
  rw [slope b, b.second, ha] at hm
  exact lt_irrefl _ hm

theorem no_valley {p : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (a b c : Chord p m n) (hab : a.l < b.l) (hbc : b.l < c.l) :
    min (a.value d) (c.value d) < b.value d := by
  have hu := ordered hp hab
  have hv := ordered hp hbc
  have hbb := b.hlm.trans b.hmu
  obtain ⟨A,B,C,h1,h2,h3⟩ := three_plane hp (kernel d) a.hl hab hbb b.hu
  obtain ⟨D,E,F,k1,k2,k3⟩ := three_plane hp (kernel d) b.hl hbb hv c.hu
  by_contra! h
  have ha := h.trans (min_le_left _ _)
  have hc := h.trans (min_le_right _ _)
  have z {A B C x : ℝ} (hz : plane p A B C x = kernel d x) :
      residual p d 1 A B C x = 0 := by rw [residual, one_mul, hz, sub_self]
  rcases le_total F C with hle | hle
  · have hp' := (compare_planes hp b.hl hbb hv c.hu hle (k2.trans h3.symm)).2
      (k1.trans h2.symm)
    have hz : 0 ≤ residual p d 1 A B C c.u := by
      rw [residual, one_mul, sub_nonneg]
      exact hp'.trans_eq k3
    have hr := a.right_nonneg b (z h2) (z h3) ha (z h1)
    exact no_alternating_residual hp hd A B C a.hl hab (b.hlm.trans a.hmu) hu hv c.hu
      ((z h2).le.trans (z h1).ge) ((z h2).le.trans hr) ((z h3).le.trans hr) ((z h3).le.trans hz)
  · have hp' := (compare_planes hp a.hl hab hbb b.hu hle (h2.trans k1.symm)).1
      (h3.trans k2.symm)
    have hz : 0 ≤ residual p d 1 D E F a.l := by
      rw [residual, one_mul, sub_nonneg]
      exact hp'.trans_eq h1
    have hl := c.left_nonneg b (z k1) (z k2) hc (z k3)
    exact no_alternating_residual hp hd D E F a.hl hab hbc (c.hlm.trans b.hmu) hv c.hu
      ((z k1).le.trans hz) ((z k1).le.trans hl) ((z k2).le.trans hl) ((z k2).le.trans (z k3).ge)

end Chord
end PulseThermal
