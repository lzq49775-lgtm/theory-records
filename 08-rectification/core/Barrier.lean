import Series

/-! A sharp family of bounds for a three-temperature-band material library. -/

namespace Diode
noncomputable section
open Material

/-- R times the comparison temperature. -/
def height (a q L R t s x : ℝ) : ℝ :=
  R * L - x - q * (ramp a t x + hp s x)

structure Match (a d q L R t s : ℝ) : Prop where
  ha : 0 ≤ a
  hat : a ≤ t
  htd : t ≤ d
  hds : d ≤ s
  hsL : s ≤ L
  hq : 0 ≤ q
  hR : 0 < R
  ht : height a q L R t s t = R*d
  hs : height a q L R t s s = R*a
  hL : height a q L R t s L = 0

variable {a d q L R t s : ℝ}

private theorem scale_hp (hR : 0 < R) (a x : ℝ) :
    R * hp a (x/R) = hp (R*a) x := by
  rcases le_total x (R*a) with hx | hx
  · have h := (div_le_iff₀ hR).mpr (show x ≤ a * R by rwa [mul_comm])
    rw [hp_low h, hp_low hx, mul_zero]
  · have h := (le_div_iff₀ hR).mpr (show a * R ≤ x by rwa [mul_comm])
    rw [hp_high h, hp_high hx, mul_sub, mul_div_cancel₀ _ hR.ne']

theorem Match.dec (m : Match a d q L R t s) : Antitone (height a q L R t s) := by
  intro x y h
  exact sub_le_sub (sub_le_sub_left h _)
    (mul_le_mul_of_nonneg_left (add_le_add (ramp_mono m.hat h) (hp_mono s h)) m.hq)

theorem Match.lower (m : Match a d q L R t s) (x : ℝ) :
    R * hp a (height a q L R t s x / R) =
      height a q L R t s x - R*a + (1+q) * hp s x := by
  rw [scale_hp m.hR]
  rcases le_total x s with h | h
  · rw [hp_high (m.hs ▸ m.dec h : R*a ≤ height a q L R t s x), hp_low h]
    ring
  · have hts := m.htd.trans m.hds
    have has := m.hat.trans hts
    have hs := m.hs
    have hh := (m.dec h).trans_eq m.hs
    rw [hp_low hh]
    unfold height ramp at hs ⊢
    rw [hp_high has, hp_high hts, hp_low (le_refl s)] at hs
    rw [hp_high (has.trans h), hp_high (hts.trans h), hp_high h]
    linarith only [hs]

theorem Match.upper (m : Match a d q L R t s) (x : ℝ) :
    R * hp d (height a q L R t s x / R) =
      height a q L R t s x - R*d + hp t x + q * hp s x := by
  rw [scale_hp m.hR]
  have hts := m.htd.trans m.hds
  rcases le_total x t with h | h
  · have hh := (le_of_eq m.ht.symm).trans (m.dec h)
    rw [hp_high hh, hp_low h, hp_low (h.trans hts)]
    ring
  · have ht := m.ht
    have hh := (m.dec h).trans_eq m.ht
    rw [hp_low hh]
    unfold height ramp at ht ⊢
    rw [hp_high m.hat, hp_low (le_refl t), hp_low hts] at ht
    rw [hp_high (m.hat.trans h), hp_high h]
    linarith only [ht]

theorem Match.barrier (m : Match a d q L R t s) (i : Material) :
    Antitone (fun x => law a d q i x + R * law a d q i (height a q L R t s x / R)) := by
  have hx (x : ℝ) : R * (height a q L R t s x / R) = height a q L R t s x :=
    mul_div_cancel₀ _ m.hR.ne'
  intro x y h
  have hr := ramp_mono m.hat h
  have hs := hp_mono s h
  cases i with
  | A =>
    simp only [law, hx]
    unfold height
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hr hs) m.hq]
  | B =>
    have form (z : ℝ) :
        law a d q B z + R * law a d q B (height a q L R t s z / R) =
        R * (L+q*(d-a)) - q * hp d z := by
      simp only [law, ramp]
      rw [mul_add R, hx, mul_left_comm R q, mul_sub R, m.lower, m.upper]
      unfold height ramp
      ring
    simp only [form]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hp_mono d h) m.hq) _
  | C =>
    have form (z : ℝ) :
        law a d q C z + R * law a d q C (height a q L R t s z / R) =
        R*((1+q)*L-q*a) - q*((z-hp t z) + q * ramp a t z) := by
      simp only [law]
      rw [mul_add R, hx, mul_left_comm R q, m.lower]
      unfold height ramp
      ring
    simp only [form]
    have ht : x - hp t x ≤ y - hp t y := by
      rcases le_total y t with hy | hy
      · rw [hp_low hy, hp_low (h.trans hy)]
        linarith
      · rw [hp_high hy]
        have hle : x-t ≤ hp t x := le_max_left _ _
        linarith
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (add_le_add ht (mul_le_mul_of_nonneg_left hr m.hq)) m.hq) _

/-- This is independent of the size or decomposition depth of the SP network. -/
theorem Match.bound (m : Match a d q L R t s) {f r : ℝ}
    (net : SP (law a d q) 0 L L 0 f r) : f ≤ R*r := by
  have h0 : height a q L R t s 0 = R*L := by
    unfold height ramp
    rw [hp_low m.ha, hp_low (m.ha.trans m.hat),
      hp_low (m.ha.trans (m.hat.trans (m.htd.trans m.hds)))]
    ring
  apply net.compare (law_strict (m.hat.trans m.htd) m.hq) m.hR
    (fun z => height a q L R t s z / R) m.barrier
  · exact m.ha.trans (m.hat.trans (m.htd.trans (m.hds.trans m.hsL)))
  · rw [h0, mul_div_cancel_left₀ _ m.hR.ne']
  · rw [m.hL, zero_div]

abbrev critical := law 16 17 63
abbrev equalBands := law 1 2 63

theorem match_critical : Match 16 17 63 21 4 16 20 := by
  constructor <;> norm_num [height, ramp, hp, max_def]

theorem match_equal : Match 1 2 63 3 (43/22) (1429/1408) (4181/1408) := by
  constructor <;> norm_num [height, ramp, hp, max_def]

theorem critical_sp {f r : ℝ} (h : SP critical 0 21 21 0 f r) : f ≤ 4*r :=
  match_critical.bound h

theorem equal_sp {f r : ℝ} (h : SP equalBands 0 3 3 0 f r) : f ≤ (43/22)*r :=
  match_equal.bound h

/-- Explicit matched two-edge devices in the two reference cases. -/
theorem critical_attained : SP critical 0 21 21 0 4 1 := by
  apply SP.series (t := 16) (z := 17)
  · convert SP.link (K := critical) A (1/4) (by norm_num) 0 16 21 17 using 1 <;>
      norm_num [critical, law, ramp, hp, max_def]
  · convert SP.link (K := critical) C (1/80) (by norm_num) 16 21 17 0 using 1 <;>
      norm_num [critical, law, ramp, hp, max_def]

theorem equal_attained : SP equalBands 0 3 3 0 (43/22) 1 := by
  apply SP.series (t := 1429/1408) (z := 2)
  · convert SP.link (K := equalBands) B 1 (by norm_num) 0 (1429/1408) 3 2 using 1 <;>
      norm_num [equalBands, law, ramp, hp, max_def]
  · convert SP.link (K := equalBands) C (1/65) (by norm_num) (1429/1408) 3 2 0 using 1 <;>
      norm_num [equalBands, law, ramp, hp, max_def]

end
end Diode

