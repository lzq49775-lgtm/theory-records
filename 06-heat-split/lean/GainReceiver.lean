import GainAtoms

noncomputable section
namespace Gain
open Real
variable {t : ℝ} {k : ℕ} {v : S}

/-- Linear support inequalities for the two quadratic estimates.
These can be summed without dividing by any component temperature. -/
theorem support (ht : 0 < t) (hb : t < 1) (h : Mix t k v) (a : ℝ) :
    v.F ≤ v.E ∧ v.E ≤ v.J ∧ v.E ≤ v.z ∧
    rise t*(v.z-v.E) ≤ 4*v.p ∧
    rise t*(2*a*(v.z-v.E)-a^2*v.z) ≤ 4*sigma*v.p ∧
    2*a*(v.z-v.E)-a^2*v.z ≤ 2*(v.z-v.J) ∧
    v.c ≤ k*cap t*temp t v := by
  induction h with
  | empty => simp [nil,temp]
  | @add w u d _ hd hu ih =>
    obtain ⟨hz,he,hE,_,hfe,hej,hj⟩ := atom_geometry ht hb hu
    obtain ⟨hu0,_,hul⟩ := atom_log ht hb hu
    have hh := (atom_cap ht hb hu).2.2.2.1
    have hd0 := (rise_pos ht hb).le
    have h0 : rise t*(-log u.E) ≤ 4*u.p := by linarith only [hul,hu0]
    have h1 : rise t*(u.z-u.E) ≤ 4*u.p := by
      rw [hz]
      exact (mul_le_mul_of_nonneg_left (by linarith only [log_le_sub_one_of_pos he]) hd0).trans h0
    have h2 : 2*a*(u.z-u.E)-a^2*u.z ≤ (1-u.E)^2 := by
      rw [hz]; linarith only [sq_nonneg (a-(1-u.E))]
    have h3 : rise t*(2*a*(u.z-u.E)-a^2*u.z) ≤ 4*sigma*u.p := by
      linarith only [mul_le_mul_of_nonneg_left (h2.trans (sigma_ineq he hE)) hd0,
        mul_le_mul_of_nonneg_left h0 sigma_pos.le]
    have h4 : 2*a*(u.z-u.E)-a^2*u.z ≤ 2*(u.z-u.J) := by
      exact h2.trans (by rw [hz]; exact hj)
    obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := ih
    unfold temp at a7 hh
    dsimp [plus,temp]
    exact ⟨add_le_add a1 (mul_le_mul_of_nonneg_left hfe hd.le),
      add_le_add a2 (mul_le_mul_of_nonneg_left hej hd.le),
      add_le_add a3 (mul_le_mul_of_nonneg_left (hE.le.trans_eq hz.symm) hd.le),
      by linarith only [a4,mul_le_mul_of_nonneg_left h1 hd.le],
      by linarith only [a5,mul_le_mul_of_nonneg_left h3 hd.le],
      by linarith only [a6,mul_le_mul_of_nonneg_left h4 hd.le],
      by linarith only [a7,mul_le_mul_of_nonneg_left hh hd.le]⟩

/-- Both receiver estimates, in temperature units. -/
theorem receiver (ht : 0 < t) (hb : t < 1) (h : Mix t k v) (hz : 0 < v.z) :
    rise t*(v.z-v.E)^2 ≤ 4*sigma*v.p*v.z ∧
    rise t*(v.z-v.E)^3 ≤ 8*v.p*(v.z-v.J)*v.z := by
  let a := (v.z-v.E)/v.z
  have he : (2*a*(v.z-v.E)-a^2*v.z)*v.z = (v.z-v.E)^2 := by
    unfold a; field_simp; ring
  obtain ⟨_,_,h0,h1,h2,h3,_⟩ := support ht hb h a
  have hs := mul_le_mul_of_nonneg_right h3 hz.le
  have hd := mul_le_mul_of_nonneg_right h2 hz.le
  rw [he] at hs
  rw [mul_assoc,he] at hd
  refine ⟨hd, ?_⟩
  have h4 := mul_nonneg (rise_pos ht hb).le (sub_nonneg.mpr h0)
  linarith only [mul_le_mul h1 hs (sq_nonneg _) (h4.trans h1)]

theorem cap_bound (ht : 0 < t) : (1-t)*cap t ≤ 2/9 := by
  rw [cap, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (1-3*t)]

/-- Equation (5) without division. -/
theorem donor_base (ht : 0 < t) (hb : t < 1) (h : Mix t k v)
    {n : ℝ} (hn : (k:ℝ) ≤ n) (hT : 0 ≤ temp t v) :
    9*(1-t)*v.c ≤ 2*n*temp t v := by
  have hi := (support ht hb h 0).2.2.2.2.2.2
  have h1 := mul_le_mul_of_nonneg_right (cap_bound ht) (by positivity : 0 ≤ (k:ℝ)*temp t v)
  linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hb.le),
    h1,mul_le_mul_of_nonneg_right hn hT]

end Gain
