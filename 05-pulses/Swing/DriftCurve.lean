import Swing.DriftNodes

/-! Equal-endpoint Chebyshev curves and their support. -/
noncomputable section
open Set Polynomial Polynomial.Chebyshev
open scoped Real
namespace PulseThermal.Swing.Cycle.Drift

variable {n i : ℕ} {a : ℝ}

theorem curve_degree (n : ℕ) (a : ℝ) : (curve n a).natDegree ≤ n := by
  unfold curve
  rw [natDegree_comp]
  have h : (C ((right a-1)/2) + C (width n a/2)*X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [natDegree_C]; decide
    · apply natDegree_mul_le.trans
      rw [natDegree_C,natDegree_X,zero_add]
  exact (Nat.mul_le_mul_left _ h).trans (by simpa using p_degree n)

theorem curve_H (n : ℕ) (a z : ℝ) :
    (curve n a).eval z = H n ((right a-1)/2 + width n a/2*z) := by
  simp [curve,eval_comp,H]

theorem curve_eq (n : ℕ) (a z : ℝ) :
    (curve n a).eval z = (T ℝ (n:ℤ)).eval (right a + width n a*z) := by
  rw [curve_H,H_eq]
  congr 1
  ring

theorem curve_bound (hn : 3 ≤ n) (ha : a ∈ Icc 0 (gap n)) (x : ℝ)
    (hx : x ∈ Icc (-1:ℝ) 0) : |(curve n a).eval x| ≤ 1 := by
  have hp := (width_pos hn ha).le
  have h1 : -1 ≤ right a + width n a*x := by
    have h := mul_le_mul_of_nonneg_left hx.1 hp
    unfold width left at *
    linarith only [h,Real.cos_le_one (gap n-a)]
  have h2 : right a + width n a*x ≤ 1 :=
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp hx.2)).trans (Real.cos_le_one a)
  rw [curve_eq,← Real.cos_arccos h1 h2,T_real_cos]
  exact Real.abs_cos_le_one _

theorem curve_zero (n : ℕ) (a : ℝ) : (curve n a).eval 0 = Real.cos (n*a) := by
  rw [curve_eq,mul_zero,add_zero,right,T_real_cos]
  push_cast
  rfl

theorem curve_tie (hn : 3 ≤ n) (ho : Odd n) (a : ℝ) :
    (curve n a).eval (-1) = (curve n a).eval 0 := by
  have he : right a + width n a*(-1) = Real.cos (π-(gap n-a)) := by
    rw [Real.cos_pi_sub,width,left]
    ring
  have hh : (↑(n:ℤ):ℝ)*(π-(gap n-a)) = ((n-1:ℕ):ℝ)*π - (-(n:ℝ)*a) := by
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,gap]
    have h : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hEven : Even (n-1) := by
    obtain ⟨k,h⟩ := ho
    exact ⟨k,by omega⟩
  rw [curve_zero,curve_eq,he,T_real_cos,hh,Real.cos_nat_mul_pi_sub,hEven.neg_one_pow,
    one_mul,neg_mul,Real.cos_neg]

theorem curve_contact (hn : 3 ≤ n) (ha : a ∈ Icc 0 (gap n)) (i : ℕ) :
    (curve n a).eval (site n a i) = (-1:ℝ)^i := by
  have he := ripple (by omega : 0 < n) i
  rw [H_eq,node,show 1+2*((Real.cos (angle n i)-1)/2) = Real.cos (angle n i) by ring] at he
  rw [curve_eq,site,mul_div_cancel₀ _ (width_pos hn ha).ne']
  convert he using 2
  ring

theorem curve_large (hn : 3 ≤ n) (ha : a ∈ Icc 0 (gap n)) :
    1 < (curve n a).eval 1 := by
  let x := (right a-1)/2 + width n a/2*1
  have hx : 0 < x := by
    have h : 1/2 ≤ right a := half_cos hn ha
    unfold x
    linarith only [h,width_ok hn ha]
  have hg (j : ℕ) : 1 ≤ H j x ∧ H j x < H (j+1) x := by
    induction j with
    | zero => rw [H_zero,H_one]; constructor <;> linarith only [hx]
    | succ j ih =>
      rw [H_step]
      have hp : 0 < H (j+1) x := by linarith only [ih.1,ih.2]
      constructor <;> linarith only [ih.1,ih.2,mul_pos hp hx]
  rw [curve_H]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  change 1 < H n x
  rw [hk]
  exact (hg k).1.trans_lt (hg k).2

end PulseThermal.Swing.Cycle.Drift
