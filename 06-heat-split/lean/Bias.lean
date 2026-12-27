import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Bias in the temperature recurrence of Jäschke and Skogestad (2014).
Index 0 is the feed. Stages 1 through N have an increasing cold-side
temperature and a strictly positive outlet approach. The argument here is
algebraic, conditional on the two recurrences in `Branch`.
-/

noncomputable section
open Finset
namespace Bias

/-- In (A.12), x,y,z denote the first three shifted cold outlets, and u,v
the first two shifted hot inlets. Subtract the second numerator after
clearing the common denominator u (v-x) (H₃-y) from the first numerator. -/
theorem appendix_A12 (x y z u v : ℝ) :
    (-x^2*y*u + x^2*y*v + x^2*z*u - x^2*z*v - x^2*y^2 + z^2*u*v +
      x*y^2*u - y^2*u*v - x*z^2*u + x^2*y*z - y^2*z*u + y^3*u) -
    (z-y)*((z+y)*u*(v-x) - (y-x)*((y+x)*u-x^2)) =
    -x^2*(v-x)*(z-y) := by ring

/-- a is the published increment, b the corrected increment (twice the
stage duty derivative), and S the cumulative corrected increment.
r is the ratio of cold temperature rise to inlet temperature difference. -/
structure Branch (N : ℕ) where
  θ : ℕ → ℝ
  r : ℕ → ℝ
  a : ℕ → ℝ
  b : ℕ → ℝ
  S : ℕ → ℝ
  feed : θ 0 = 0
  a0 : a 0 = 0
  s0 : S 0 = 0
  rise : ∀ i, i < N → θ i < θ (i+1)
  pos : ∀ i, i < N → 0 < r (i+1)
  below : ∀ i, i < N → r (i+1) < 1
  published : ∀ i, i < N → a (i+1) = r (i+1) * (θ (i+1) + θ i - a i)
  corrected : ∀ i, i < N → b (i+1) = r (i+1) * (θ (i+1) + θ i - S i)
  total : ∀ i, i < N → S (i+1) = S i + b (i+1)

variable {N : ℕ} (B : Branch N)

/-- The stage error depends on all previous corrected increments. -/
theorem stage_error (i : ℕ) (hi : i < N) :
    B.a (i+1) - B.b (i+1) = B.r (i+1) * (B.S i - B.a i) := by
  rw [B.published i hi, B.corrected i hi]
  ring

/-- The gap carried to the next stage is at least the previous a. -/
theorem gap (i : ℕ) (hi : i < N) :
    B.S (i+1) - B.a (i+1) =
      B.a i + (1 - B.r (i+1)) * (B.S i - B.a i) := by
  rw [B.total i hi]
  linarith only [stage_error B i hi]

private theorem invariant (i : ℕ) (hi : i ≤ N) :
    0 ≤ B.a i ∧ B.a i ≤ B.S i ∧ B.S i ≤ 2 * B.θ i := by
  induction i with
  | zero => simp [B.feed, B.a0, B.s0]
  | succ i ih =>
    obtain ⟨ha, has, hs⟩ := ih (Nat.le_of_succ_le hi)
    have ht := B.rise i hi
    have hp := B.pos i hi
    have hr := sub_pos.mpr (B.below i hi)
    refine ⟨?_, ?_, ?_⟩
    · rw [B.published i hi]
      exact mul_nonneg hp.le (by linarith only [has, hs, ht])
    · exact sub_nonneg.mp ((gap B i hi).symm ▸
        add_nonneg ha (mul_nonneg hr.le (sub_nonneg.mpr has)) :
        0 ≤ B.S (i+1) - B.a (i+1))
    · have hpos : 0 < B.θ (i+1) + B.θ i - B.S i := by linarith
      rw [B.total i hi, B.corrected i hi]
      linarith only [ht, mul_pos hr hpos]

/-- The first two increments agree exactly. -/
theorem first_two (i : ℕ) (hi : i < N) (h : i ≤ 1) :
    B.a (i+1) = B.b (i+1) := by
  apply sub_eq_zero.mp
  rw [stage_error B i hi]
  cases i with
  | zero => simp [B.a0, B.s0]
  | succ i =>
    have he : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ h)
    subst i
    rw [gap B 0 (Nat.lt_of_succ_lt hi)]
    simp [B.a0, B.s0]

/-- Every stage from the third onward has a strict upward bias. -/
theorem strict_bias (i : ℕ) (hi : i + 2 < N) :
    B.b (i+3) < B.a (i+3) := by
  have hi1 := Nat.lt_of_succ_lt hi
  have hi0 := Nat.lt_of_succ_lt hi1
  obtain ⟨_, ha, hs⟩ := invariant B i hi0.le
  have hp : 0 < B.a (i+1) := by
    rw [B.published i hi0]
    exact mul_pos (B.pos i hi0) (by linarith only [B.rise i hi0, ha, hs])
  apply sub_pos.mp
  rw [stage_error B (i+2) hi, gap B (i+1) hi1]
  exact mul_pos (B.pos _ hi) (add_pos_of_pos_of_nonneg hp
    (mul_nonneg (sub_nonneg.mpr (B.below _ hi1).le)
      (sub_nonneg.mpr (invariant B (i+1) hi1.le).2.1)))

/-- All positive price vectors preserve strict aggregate bias for N ≥ 3.
The sums use the shifted index i+1 to cover exactly stages 1,...,N. -/
theorem weighted_bias (p : ℕ → ℝ) (hp : ∀ i, i < N → 0 < p (i+1)) (hN : 3 ≤ N) :
    (∑ i ∈ range N, p (i+1) * B.b (i+1)) <
    (∑ i ∈ range N, p (i+1) * B.a (i+1)) := by
  apply sum_lt_sum
  · intro i hi
    have h := mem_range.mp hi
    apply mul_le_mul_of_nonneg_left _ (hp i h).le
    match i with
    | 0 => exact (first_two B 0 h (by decide)).symm.le
    | 1 => exact (first_two B 1 h (by decide)).symm.le
    | j + 2 => exact (strict_bias B j h).le
  · exact ⟨2, mem_range.mpr hN, mul_lt_mul_of_pos_left (strict_bias B 0 hN) (hp 2 hN)⟩

/-- Each corrected increment is positive, so the corrected total increases. -/
theorem total_increases (i : ℕ) (hi : i < N) : B.S i < B.S (i+1) := by
  rw [B.total i hi, B.corrected i hi]
  exact lt_add_of_pos_right _ (mul_pos (B.pos i hi)
    (by linarith only [B.rise i hi, (invariant B i hi.le).2.2]))

/-- The corrected total covers the most recent pair of published increments. -/
theorem adjacent_pair (i : ℕ) (hi : i < N) : B.a i + B.a (i+1) ≤ B.S (i+1) := by
  have h := mul_nonneg (sub_nonneg.mpr (B.below i hi).le)
    (sub_nonneg.mpr (invariant B i hi.le).2.1)
  linarith only [gap B i hi, h]

private theorem two_total (hn : 2 ≤ N) : B.a 1 + B.a 2 = B.S 2 := by
  have h : 0 < N := by omega
  linarith only [B.s0, B.total 0 h, B.total 1 hn, first_two B 0 h (by decide),
    first_two B 1 hn le_rfl]

/-- At stage three the excess is r₃ a₁. The first temperature rise
and the third-stage averaging law make this less than S₃ / 2. -/
private theorem three_total (hn : 3 ≤ N) :
    2 * (B.a 1 + B.a 2 + B.a 3) < 3 * B.S 3 := by
  have h0 : 0 < N := by omega
  have h1 : 1 < N := by omega
  have ha : B.a 1 < B.θ 1 := by
    have hθ : 0 < B.θ 1 := by linarith only [B.rise 0 h0, B.feed]
    rw [B.published 0 h0, B.feed, B.a0, add_zero, sub_zero]
    exact mul_lt_of_lt_one_left hθ (B.below 0 h0)
  have hθ : 2 * B.a 1 < B.θ 3 + B.θ 2 :=
    by linarith only [ha, B.rise 1 h1, B.rise 2 hn]
  have hs : 0 ≤ B.S 2 := (invariant B 2 h1).1.trans (invariant B 2 h1).2.1
  have hbound : B.r 3 * (2 * B.a 1) < B.S 3 := by
    rw [B.total 2 hn, B.corrected 2 hn]
    linarith only [mul_lt_mul_of_pos_left hθ (B.pos 2 hn),
      mul_nonneg (sub_pos.mpr (B.below 2 hn)).le hs]
  have he : B.a 3 - B.b 3 = B.r 3 * B.a 1 := by
    rw [stage_error B 2 hn, ← two_total B h1, add_sub_cancel_right]
  linarith only [two_total B h1, B.total 2 hn, he, hbound]

/-- Universal n/2 bound on the unweighted published score relative
to the corrected score. The inequality is strict for n ≥ 3. -/
theorem upper_bound (n : ℕ) (hmin : 2 ≤ n) (hn : n ≤ N) :
    2 * (∑ i ∈ range n, B.a (i+1)) ≤ (n : ℝ) * B.S n ∧
    (3 ≤ n → 2 * (∑ i ∈ range n, B.a (i+1)) < (n : ℝ) * B.S n) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => omega
  | more n ih _ =>
    by_cases h : 2 ≤ n
    · have hs := (total_increases B n (by omega)).trans (total_increases B (n+1) hn)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hstrict : 2 * (∑ i ∈ range (n+2), B.a (i+1)) <
          ((n+2 : ℕ) : ℝ) * B.S (n+2) := by
        rw [sum_range_succ, sum_range_succ, Nat.cast_add, Nat.cast_ofNat]
        linarith only [(ih h (by omega)).1, adjacent_pair B (n+1) hn,
          mul_lt_mul_of_pos_left hs hnpos]
      exact ⟨hstrict.le, fun _ => hstrict⟩
    · have hsmall : n = 0 ∨ n = 1 := by omega
      rcases hsmall with rfl | rfl
      · refine ⟨?_, fun hbad => by omega⟩
        norm_num [sum_range_succ, two_total B hn]
      · have hstrict : 2 * (∑ i ∈ range 3, B.a (i+1)) < ((3 : ℕ) : ℝ) * B.S 3 := by
          simpa [sum_range_succ] using three_total B hn
        exact ⟨hstrict.le, fun _ => hstrict⟩

#print axioms appendix_A12
#print axioms stage_error
#print axioms gap
#print axioms first_two
#print axioms strict_bias
#print axioms weighted_bias
#print axioms total_increases
#print axioms adjacent_pair
#print axioms upper_bound

end Bias
