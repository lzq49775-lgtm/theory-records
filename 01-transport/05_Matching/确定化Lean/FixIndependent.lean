import FixProduct

/-! Independence of one coordinate from functions that do not read it. -/
open Finset
namespace Fixing
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
  {p : I → A → ℚ} {f : (I → A) → ℚ}

theorem coord (hp : Good p) (i : I) (g : A → ℚ) :
    avg p (fun x => g (x i)) = ∑ a, p i a * g a := by
  let w (j : I) (a : A) := p j a * if j = i then g a else 1
  have hw (x : I → A) : density p x * g (x i) = ∏ j, w j (x j) := by
    simp only [w,prod_mul_distrib,density]
    rw [prod_ite_eq' univ i (fun j => g (x j)),if_pos (mem_univ _)]
  have hj (j : I) (hne : j ≠ i) : ∑ a, w j a = 1 := by simp [w,hne,hp.norm]
  unfold avg
  simp only [hw]
  rw [← Fintype.prod_sum w,prod_eq_single_of_mem i (mem_univ _) (fun j _ h => hj j h)]
  simp [w]

theorem indep (hp : Good p) (i : I) (hf : Reads f (univ.erase i)) (g : A → ℚ) :
    avg p (fun x => f x * g (x i)) = avg p f * (∑ a, p i a * g a) := by
  let F (x : (I → A) × (I → A)) := density p x.1 * density p x.2 * (f x.1 * g (x.1 i))
  have hleft : ∑ x, F x = avg p (fun x => f x * g (x i)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [F,← sum_mul,← mul_sum,hp.total,mul_one]
  have hright : ∑ x, F (swapAt {i} x) = avg p f * (∑ a, p i a * g a) := by
    have he (x : (I → A) × (I → A)) :
        F (swapAt {i} x) = (density p x.1 * f x.1) * (density p x.2 * g (x.2 i)) := by
      have hs : f (swapAt {i} x).1 = f x.1 := hf _ _ fun j hj => by
        simp [swapAt,(mem_erase.mp hj).1]
      have hg : (swapAt {i} x).1 i = x.2 i := by simp [swapAt]
      unfold F
      rw [swap_density (p := p) (q := p) (R := {i}) (fun _ _ => rfl),hs,hg]
      ring
    simp only [he,Fintype.sum_prod_type,← mul_sum,← sum_mul]
    rw [← coord hp i g]
    rfl
  rw [← hleft,← hright]
  exact (Equiv.sum_comp (swap_twice {i}).toPerm F).symm

def coin (p : I → A → ℚ) (i : I) (a b : A) (c : ℚ) [DecidableEq A] (j : I) (x : A) :=
  if j = i then (if x = a then c else 0) + (if x = b then 1-c else 0) else p j x

variable [DecidableEq A]
omit [Fintype I] in
theorem good_coin (hp : Good p) (i : I) (a b : A) {c : ℚ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    Good (coin p i a b c) := by
  constructor
  · intro j x
    by_cases h : j = i
    · simp only [coin,if_pos h]
      split_ifs <;> linarith
    simpa [coin,h] using hp.pos j x
  intro j
  by_cases h : j = i
  · simp [coin,h,sum_add_distrib]
  simpa [coin,h] using hp.norm j

omit [Fintype I] in
theorem coin_avg (p : I → A → ℚ) (i : I) (a b : A) (c : ℚ) (g : A → ℚ) :
    ∑ x, coin p i a b c i x * g x = c * g a + (1-c)*g b := by
  simp [coin,add_mul,ite_mul,sum_add_distrib]

end Fixing
