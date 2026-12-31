import NetworkLimit

/- Local lemmas for the additional contrast-dependent bound.
   The global strip induction for that refinement is a written proof. -/
namespace Diode.Odd.Overlap
noncomputable section
variable {x y c R P D r s H : ℝ}

/-- At the join, x is the new U increment, y the previous U increment,
    P the previous reduced width. -/
theorem seam (hp : 0<P) (hd : 0<D) (hc : 0≤c) (hu : c≤1/2)
    (hx : 0≤x) (he : x≤c*D) (hy : y≤R*x) (hr : R*(c*D)≤P) :
    (c*D-x)/((1-c)*D) ≤ 1-y/P := by
  have p := mul_pos (by linarith : 0<1-c) hd
  by_cases hz : c=0
  · subst c
    have ex : x=0 := by linarith
    rw [ex] at hy ⊢
    simp only [mul_zero,zero_mul,sub_zero,zero_div] at hy ⊢
    linarith only [div_nonpos_of_nonpos_of_nonneg hy hp.le]
  have a := mul_pos (lt_of_le_of_ne hc (Ne.symm hz)) hd
  calc
    _ ≤ (c*D-x)/(c*D) := div_le_div_of_nonneg_left (sub_nonneg.mpr he) a
      (mul_le_mul_of_nonneg_right (by linarith) hd.le)
    _ = 1-x/(c*D) := by rw [sub_div,div_self a.ne']
    _ ≤ _ := by
      apply sub_le_sub_left
      rw [div_le_div_iff₀ hp a]
      linarith only [mul_le_mul_of_nonneg_right hy a.le,mul_le_mul_of_nonneg_left hr hx]

theorem savings (h : 2≤H) (u : 0<r) (v : 0<s) (p : 1≤r*s*H^2) :
    1/H ≤ min (1/2) (r/2) + min (1/2) (s/2) := by
  have hp : 0<H := by linarith
  have a : 1/H ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h
  rcases le_or_gt (1/2) (r/2) with l|l
  · rw [min_eq_left l]
    exact a.trans (le_add_of_nonneg_right (le_min (by norm_num) (by linarith)))
  rw [min_eq_right l.le]
  rcases le_or_gt (1/2) (s/2) with m|m
  · rw [min_eq_left m];linarith
  rw [min_eq_right m.le,div_le_iff₀ hp]
  have q : 0 < (r/2+s/2)*H := by positivity
  nlinarith only [p,sq_nonneg ((r-s)*H),q]

/-- Cost and bottom profile of one strip. -/
theorem update {S B : ℝ} (hd : 0<D) (hc : c<1) (h : D=S*B) :
    (c*D-D+2*((1-c)*S)*B)/((1-c)*D) = 1 ∧
    ((1-c)*S)^2*B/((1-c)*D) = (1-c)*S := by
  have p := (mul_pos (sub_pos.mpr hc) hd).ne'
  constructor <;> rw [div_eq_iff p,h] <;> ring
end
end Diode.Odd.Overlap
