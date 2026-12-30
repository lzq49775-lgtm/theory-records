import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite rational product distributions and a swap proof of locality. -/
open Finset
namespace Fixing
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

structure Good (p : I → A → ℚ) : Prop where
  pos : ∀ i a, 0 ≤ p i a
  norm : ∀ i, ∑ a, p i a = 1

def density (p : I → A → ℚ) (x : I → A) := ∏ i, p i (x i)
def avg (p : I → A → ℚ) (f : (I → A) → ℚ) := ∑ x, density p x * f x

def Reads (f : (I → A) → ℚ) (R : Finset I) :=
  ∀ x y, (∀ i ∈ R, x i = y i) → f x = f y

def swapAt (R : Finset I) (xy : (I → A) × (I → A)) : (I → A) × (I → A) :=
  (fun i => if i ∈ R then xy.2 i else xy.1 i,
   fun i => if i ∈ R then xy.1 i else xy.2 i)

variable {p q : I → A → ℚ} {R : Finset I} {f : (I → A) → ℚ}

omit [DecidableEq A] in
theorem Good.total (hp : Good p) : ∑ x, density p x = 1 := by
  unfold density
  rw [← Fintype.prod_sum p]
  simp [hp.norm]

omit [DecidableEq A] [DecidableEq I] in
theorem Good.nonneg (hp : Good p) (x : I → A) : 0 ≤ density p x :=
  prod_nonneg fun _ _ => hp.pos _ _

omit [DecidableEq A] in
theorem Good.range (hp : Good p) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ avg p f ∧ avg p f ≤ 1 := by
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (hp.nonneg x) (hf x).1
  exact (sum_le_sum fun x _ => mul_le_of_le_one_right (hp.nonneg x) (hf x).2).trans hp.total.le

omit [Fintype I] [Fintype A] [DecidableEq A] in
theorem swap_twice (R : Finset I) : Function.Involutive (swapAt (A := A) R) := by
  intro x
  ext i <;> by_cases hi : i ∈ R <;> simp [swapAt,hi]

omit [Fintype A] [DecidableEq A] in
theorem swap_density (heq : ∀ i ∈ R, p i = q i) (x : (I → A) × (I → A)) :
    density p (swapAt R x).1 * density q (swapAt R x).2 =
    density p x.1 * density q x.2 := by
  unfold density
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R
  · simp [swapAt,hi,heq i hi,mul_comm]
  simp [swapAt,hi]

omit [DecidableEq A] in
theorem agree (hp : Good p) (hq : Good q) (hf : Reads f R) (heq : ∀ i ∈ R, p i = q i) :
    avg p f = avg q f := by
  let F (x : (I → A) × (I → A)) := density p x.1 * density q x.2 * f x.1
  have hleft : ∑ x, F x = avg p f := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [F,← sum_mul, ← mul_sum,hq.total,mul_one]
  have hright : ∑ x, F (swapAt R x) = avg q f := by
    have he (x : (I → A) × (I → A)) :
        F (swapAt R x) = density p x.1 * density q x.2 * f x.2 := by
      have hs : f (swapAt R x).1 = f x.2 := hf _ _ fun i hi => by simp [swapAt,hi]
      exact congrArg₂ (· * ·) (swap_density heq x) hs
    simp only [he,Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [← sum_mul,hp.total,one_mul]
  rw [← hleft,← hright]
  exact (Equiv.sum_comp (swap_twice R).toPerm F).symm

def coeff (p : I → A → ℚ) (f : (I → A) → ℚ) (i : I) (a : A) :=
  ∑ x : I → A, if x i = a then (∏ j ∈ univ.erase i, p j (x j)) * f x else 0

theorem avg_linear (q : I → A → ℚ) (f : (I → A) → ℚ) (i : I)
    (ha : ∀ j, j ≠ i → q j = p j) :
    avg q f = ∑ a, q i a * coeff p f i a := by
  simp only [coeff,mul_sum]
  rw [sum_comm]
  unfold avg
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (x i) (mem_univ _)]
  · simp only [if_pos rfl,if_true,density]
    have he : ∏ j ∈ univ.erase i, p j (x j) = ∏ j ∈ univ.erase i, q j (x j) :=
      prod_congr rfl fun j hj => by rw [ha j (mem_erase.mp hj).1]
    rw [he,← mul_assoc,mul_prod_erase _ (fun j => q j (x j)) (mem_univ i)]
  intro a _ hne
  simp [Ne.symm hne]

end Fixing
