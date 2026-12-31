import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Deletion

-- This is the original mass before transfers, including an optional copy.
theorem earlyLabel (x c δ : ℚ) (hx : 0 ≤ x) (hd : δ ≤ 1/2)
    (hc : c ≤ δ*x) : x/2+c ≤ x := by
  linarith [mul_le_mul_of_nonneg_right hd hx]

-- No comparison between final probabilities and x is used here.
theorem twoLedgers {E L : Type} (early : Finset E) (late : Finset L)
    (m x : E → ℚ) (p : L → ℚ) (A B : ℚ)
    (he : ∀ e ∈ early, m e ≤ x e) (ha : ∑ e ∈ early, x e ≤ A)
    (hl : ∀ l ∈ late, p l ≤ 1) (hb : (late.card : ℚ) ≤ B) :
    (∑ e ∈ early, m e) + (∑ l ∈ late, p l) ≤ A+B := by
  have h₁ := le_trans (Finset.sum_le_sum he) ha
  have h₂ : (∑ l ∈ late, p l) ≤ (late.card : ℚ) := by
    calc
      _ ≤ ∑ _l ∈ late, (1 : ℚ) := Finset.sum_le_sum hl
      _ = _ := by simp
  exact add_le_add h₁ (le_trans h₂ hb)

-- For each signed statistic, the transfers preserve its total expectation
-- on surviving labels. Final outputs split into fixed and discarded labels.
theorem commonStatistic (full early start fixed late : ℚ)
    (initial : full = early + start) (transfer : start = fixed + late) :
    full-fixed = early+late := by linarith

-- Recombine the dependence and support terms without a bound per final label.
theorem budget (N n d r j : ℚ)
    (hd : 1 ≤ d) (hr : 0 ≤ r) (hN : N ≤ 5*n+r) :
    4*N/d+3*r+r*j ≤ 20*n/d+(7+j)*r := by
  have pos : 0 < d := by linarith
  have key : (4*N-20*n)/d ≤ 4*r := by
    rw [div_le_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left hd hr]
  rw [sub_div] at key
  linarith

theorem numericalMargin :
    let H : ℚ := 2^172
    let ρ := 1+1/H
    let ξ := ρ/H
    let e : ℚ := 1/2^166
    let B := (4/3-2*e)*ρ+2*ξ+4*(1+ρ+ξ)/H
    (18229/10000)*e < 4/3-B ∧ 4/3-B < (18230/10000)*e := by
  norm_num

-- Regression only. Section 12 now uses a single weighted argument.
-- This checks the corrected sufficient comparison of the former large-Y branch.
theorem largeY (κ γ V Y S : ℚ) (hk : 0 ≤ κ) (hk' : κ ≤ 1/2)
    (hg : 0 ≤ γ) (hv : 0 ≤ V) (hy : V/100 ≤ Y)
    (h : 15*γ ≤ 2*κ/100) (hs : Y-2*γ*V ≤ (3-2*κ)*S) :
    Y/3+γ*V ≤ S := by
  by_contra! bad
  have fail := mul_lt_mul_of_pos_left bad (show 0 < 3-2*κ by linarith)
  linarith [mul_le_mul_of_nonneg_right h hv,
    mul_le_mul_of_nonneg_left hy hk, mul_nonneg hk (mul_nonneg hg hv)]

theorem fixedComparison :
    let κ : ℚ := 1/2^155
    let γ : ℚ := 1/2^165
    2*κ/100 = (512/25)*γ ∧ 15*γ < 2*κ/100 := by
  norm_num

end Deletion

-- The replay driver appends dependency checks for all theorem declarations.
