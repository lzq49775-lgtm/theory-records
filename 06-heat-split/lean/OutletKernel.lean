import AdjustMoments

/-! An integral formula for the slope of the counterflow kernel,
including equal terminal differences. I(x) = ∫₀¹ (1-t) exp(xt) dt. -/
noncomputable section
namespace Outlet
open Real Adjust Set

abbrev I (x : ℝ) := integralM 0 x
def L (x : ℝ) := 1 / E (-x)
def gain (x : ℝ) := I x / (I x + I (-x))

theorem I_zero : I 0 = 1/2 := by
  have h : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x => x - x^2/2) (weight 0 0 t) t := by
    intro t _
    have hd := hasDerivAt_id' t
    convert hd.sub ((hd.pow 2).div_const 2) using 1
    simp [weight]
  unfold I integralM
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (weight_integrable 0 0)]
  norm_num

theorem I_strict : StrictMono I :=
  strictMono_of_hasDerivAt_pos (integralM_deriv 0) (integralM_pos 1)

theorem E_I (x : ℝ) : E x = 1 + x * I x := by
  by_cases hx : x = 0
  · simp [hx, E]
  apply mul_left_cancel₀ hx
  unfold I
  linarith only [E_equation x, integralM_base x]

theorem E_diff (x : ℝ) : HasDerivAt E (exp x * I (-x)) x := by
  have hd := (((hasDerivAt_id' x).mul (integralM_deriv 0 x)).const_add 1)
  rw [show (fun t => 1 + t * integralM 0 t) = E from (funext E_I).symm] at hd
  convert hd using 1
  change exp x * I (-x) = 1 * I x + x * integralM 1 x
  by_cases hx : x = 0
  · simp [hx]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  have h := congrArg (exp x * ·) (integralM_base (-x))
  simp only [exp_neg, mul_sub, mul_inv_cancel₀ (exp_pos x).ne'] at h
  unfold I
  linarith only [h, integralM_base x, integralM_first x]

theorem E_strict : StrictMono E :=
  strictMono_of_hasDerivAt_pos E_diff (fun x => mul_pos (exp_pos x) (integralM_pos _ _))

theorem E_square (x : ℝ) : E x ^ 2 = exp x * (I x + I (-x)) := by
  by_cases hx : x = 0
  · norm_num [hx, E, I_zero]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [← mul_pow, E_equation]
  have h := congrArg (exp x * ·) (integralM_base (-x))
  simp only [exp_neg, mul_sub, mul_inv_cancel₀ (exp_pos x).ne'] at h
  unfold I
  linarith only [h, congrArg (exp x * ·) (integralM_base x)]

theorem L_formula {x : ℝ} (hx : x ≠ 0) : L x = x / (1-exp (-x)) := by
  rw [L, E, if_neg (neg_ne_zero.mpr hx), div_div_eq_mul_div, one_mul, neg_div, ← div_neg,
    neg_sub]

theorem L_zero : L 0 = 1 := by simp [L, E]

theorem L_balance (x : ℝ) : L x = x + 1 / E x := by
  have h : E x = exp x * E (-x) := by
    by_cases hx : x = 0
    · simp [hx]
    apply mul_left_cancel₀ hx
    rw [E_equation, mul_left_comm]
    have hn := E_equation (-x)
    rw [exp_neg, neg_mul, neg_eq_iff_eq_neg] at hn
    rw [hn, mul_neg, mul_sub, mul_inv_cancel₀ (exp_pos x).ne']
    ring
  rw [L, div_eq_iff (E_pos _).ne', add_mul]
  apply mul_right_cancel₀ (E_pos x).ne'
  rw [add_mul, mul_assoc (1 / E x), mul_comm (E (-x)) (E x), ← mul_assoc (1 / E x),
    div_mul_cancel₀ _ (E_pos x).ne']
  linarith only [h, congrArg (· * E (-x)) (E_equation x)]

theorem L_diff (x : ℝ) : HasDerivAt L (gain x) x := by
  have hd := (E_diff (-x)).comp x (hasDerivAt_id' x).neg
  convert (hasDerivAt_const x (1:ℝ)).div hd (E_pos (-x)).ne' using 1
  simp only [gain, Function.comp_apply, id_eq, neg_neg, E_square]
  have hp := exp_pos (-x)
  have hi : 0 < I x + I (-x) := add_pos (integralM_pos _ _) (integralM_pos _ _)
  rw [add_comm (I (-x))]
  field_simp
  ring

theorem gain_bounds (x : ℝ) : 0 < gain x ∧ gain x < 1 := by
  have hp : 0 < I x := integralM_pos _ _
  have hn : 0 < I (-x) := integralM_pos _ _
  rw [gain, div_lt_iff₀ (add_pos hp hn), one_mul]
  exact ⟨div_pos hp (add_pos hp hn), lt_add_of_pos_right _ hn⟩

theorem gain_zero : gain 0 = 1/2 := by norm_num [gain, I_zero]

theorem gain_strict : StrictMono gain := by
  intro a b h
  have hp : ∀ x, 0 < I x + I (-x) := fun x => add_pos (integralM_pos _ _) (integralM_pos _ _)
  rw [gain, gain, div_lt_div_iff₀ (hp a) (hp b)]
  linarith only [mul_lt_mul_of_pos_right (I_strict h) (integralM_pos 0 (-b)),
    mul_lt_mul_of_pos_left (I_strict (neg_lt_neg h)) (integralM_pos 0 b)]

end Outlet
