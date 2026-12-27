import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.LinearAlgebra.Lagrange
import PulseThermal.Model

/-! Shifted Chebyshev weights. All nonconstant coefficients are
nonnegative. They are applied directly to alternating increments. -/
noncomputable section
open Set Polynomial Polynomial.Chebyshev
namespace PulseThermal.Swing.Cycle

def P : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 + C 2 * X
  | n+2 => C 2*P (n+1) - P n + C 4*(X*P (n+1))

def H (n : ℕ) (x : ℝ) := (P n).eval x
def gain (n : ℕ) := H n 1
def weight {n : ℕ} (i : Fin n) := (P n).coeff (i.val+1)

theorem H_zero (x : ℝ) : H 0 x = 1 := by simp [H,P]
theorem H_one (x : ℝ) : H 1 x = 1+2*x := by simp [H,P]
theorem H_step (n : ℕ) (x : ℝ) :
    H (n+2) x = 2*(1+2*x)*H (n+1) x - H n x := by
  unfold H
  rw [P,eval_add,eval_sub,eval_mul,eval_C,eval_mul,eval_C,eval_mul,eval_X]
  ring

theorem H_eq (n : ℕ) (x : ℝ) : H n x = (T ℝ (n:ℤ)).eval (1+2*x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [H_zero]
  | one => simp [H_one]
  | more n ih jh =>
    rw [H_step,ih,jh]
    push_cast
    rw [T_add_two]
    simp

theorem H_bound (n : ℕ) {u : ℝ} (hu : u ∈ UnitSeg) : |H n (-u)| ≤ 1 := by
  have h1 : -1 ≤ 1+2*(-u) := by linarith [hu.2]
  have h2 : 1+2*(-u) ≤ 1 := by linarith [hu.1]
  rw [H_eq,← Real.cos_arccos h1 h2,T_real_cos]
  exact Real.abs_cos_le_one _

theorem H_cont (n : ℕ) : Continuous (H n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [funext H_zero]; exact continuous_const
  | one => simp only [funext H_one]; fun_prop
  | more n ih jh =>
    rw [funext (H_step n)]
    exact ((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).mul jh).sub ih

theorem H_grows {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ H n x ∧ H n x + 2 ≤ H (n+1) x := by
  induction n with
  | zero => rw [H_zero,H_one]; constructor <;> linarith
  | succ n ih =>
    rw [H_step]
    have hp : 0 < H (n+1) x := by linarith [ih.1,ih.2]
    constructor <;> nlinarith [ih.1,ih.2]

theorem gain_gt {n : ℕ} (hn : 0 < n) : 1 < gain n := by
  cases n with
  | zero => contradiction
  | succ n => unfold gain; linarith [(H_grows le_rfl n).1,(H_grows le_rfl n).2]

theorem p_degree (n : ℕ) : (P n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one =>
    rw [P]
    refine (natDegree_add_le _ _).trans ?_
    simp only [natDegree_one,natDegree_C_mul_X _ (by norm_num : (2:ℝ)≠0)]
    decide
  | more n ih jh =>
    rw [P]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_sub_le _ _).trans
      refine max_le ((natDegree_mul_le).trans ?_) (ih.trans (by omega))
      rw [natDegree_C]
      omega
    · apply natDegree_mul_le.trans
      rw [natDegree_C,zero_add]
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega

theorem p_zero (n : ℕ) : (P n).coeff 0 = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n ih jh =>
    rw [P,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul_zero,ih,jh]
    norm_num

theorem p_pos (n : ℕ) :
    ∀ k, 0 ≤ (P n).coeff k ∧ (P n).coeff k ≤ (P (n+1)).coeff k := by
  induction n with
  | zero =>
    intro k
    rw [P,P,coeff_add,coeff_C_mul,coeff_X,coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    intro k
    obtain ⟨ha,hb⟩ := ih k
    refine ⟨ha.trans hb,?_⟩
    rw [show P (n+1+1) = C 2*P (n+1) - P n + C 4*(X*P (n+1)) from rfl,
      coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul]
    have h : 0 ≤ (X*P (n+1)).coeff k := by
      cases k with
      | zero => rw [coeff_X_mul_zero]
      | succ k =>
        rw [coeff_X_mul]
        exact (ih k).1.trans (ih k).2
    linarith

theorem weight_nonneg {n : ℕ} (k : Fin n) : 0 ≤ weight k := (p_pos _ _).1

theorem expansion (n : ℕ) (x : ℝ) :
    H n x = (∑ i : Fin n, weight i*x^(i.val+1)) + 1 := by
  change (P n).eval x = (∑ i : Fin n, (P n).coeff (i.val+1)*x^(i.val+1)) + 1
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (p_degree n)),Finset.sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun i => (P n).coeff (i+1)*x^(i+1)),p_zero,pow_zero,one_mul]

theorem weight_sum (n : ℕ) : ∑ i : Fin n, weight i = gain n - 1 := by
  rw [gain,expansion]
  simp

end PulseThermal.Swing.Cycle
