import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Rational brackets used to locate the worst common outlet temperature.
Only the library error bound for the exponential Taylor polynomial is used.
All displayed decimals are exact rationals. -/
namespace Outlet.Extreme
open Real

set_option maxHeartbeats 1400000 in
theorem exp_half_left :
    0.5287417192544704692976285 < exp (-1.27451041945747367446 / 2) ∧
    exp (-1.27451041945747367446 / 2) < 0.5287417192544704692976288 := by
  have h := Real.exp_bound (x := -1.27451041945747367446 / 2) (n := 24)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  rw [abs_of_neg (show (-1.27451041945747367446 / 2 : ℝ) < 0 by norm_num)] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

set_option maxHeartbeats 1400000 in
theorem exp_delta_center :
    2.1578048419100709515083565 < exp 0.76909142804308235020 ∧
    exp 0.76909142804308235020 < 2.1578048419100709515083568 := by
  have h := Real.exp_bound (x := 0.76909142804308235020) (n := 24)
    (by rw [abs_le]; constructor <;> norm_num) (by norm_num)
  rw [abs_of_pos (show (0.76909142804308235020 : ℝ) > 0 by norm_num)] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

theorem exp_rise_center :
    0.2795678056801732678070848 < exp (-1.27451041945747367446) ∧
    exp (-1.27451041945747367446) < 0.2795678056801732678070852 := by
  have sq : exp (-1.27451041945747367446) =
      exp (-1.27451041945747367446 / 2) * exp (-1.27451041945747367446 / 2) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  rw [sq]
  obtain ⟨hl,hh⟩ := exp_half_left
  exact ⟨lt_trans (by norm_num : (0.2795678056801732678070848 : ℝ) <
      0.5287417192544704692976285 * 0.5287417192544704692976285)
      (mul_lt_mul_of_pos_left hl (by norm_num) |>.trans
        (mul_lt_mul_of_pos_right hl (exp_pos _))),
    lt_trans ((mul_lt_mul_of_pos_left hh (exp_pos _)).trans
      (mul_lt_mul_of_pos_right hh (by norm_num))) (by norm_num)⟩

end Outlet.Extreme
