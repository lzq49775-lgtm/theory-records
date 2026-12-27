import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! An independent finite moment certificate for the five-state bound. -/
noncomputable section
namespace Five
open Finset Real
set_option maxHeartbeats 1000000

private theorem small_tail {T d t : ℝ} (hd : 0 ≤ d) (hdT : d ≤ T)
    (hT : T ≤ 11/500) (ht : 0 ≤ t) :
    (7/40)*d - 7*d^2 ≤ T/5 - (4/5)*(√T)^3 - 9/25*T*t + 9/400*t := by
  have hT0 := hd.trans hdT
  have hs := Real.sqrt_nonneg T
  have hs2 := Real.sq_sqrt hT0
  have hr := Real.sqrt_nonneg d
  have hr2 := Real.sq_sqrt hd
  have hrs := Real.sqrt_le_sqrt hdT
  have hsb : √T ≤ 3/20 := by nlinarith
  have h1 : (7/40)*d - 7*d^2 ≤ d/5 - (4/5)*(√d)^3 := by
    have hq : 0 ≤ 1/40 - 4/5*√d + 7*d := by
      nlinarith [sq_nonneg (√d - 2/35)]
    have he : (√d)^3 = √d*d := by rw [pow_succ, hr2, mul_comm]
    rw [he]
    nlinarith [mul_nonneg hd hq]
  have h2 : d/5 - (4/5)*(√d)^3 ≤ T/5 - (4/5)*(√T)^3 := by
    have hm : √T * √d ≤ (3/20)*√d := mul_le_mul_of_nonneg_right hsb hr
    have hq : 0 ≤ (√T + √d)/5 - 4/5*((√T)^2 + √T*√d + (√d)^2) := by
      nlinarith [sq_nonneg (√T - √d), mul_le_mul_of_nonneg_right hsb hs,
        mul_le_mul_of_nonneg_right (hrs.trans hsb) hr]
    linarith [mul_nonneg (sub_nonneg.mpr hrs) hq]
  linarith [mul_le_mul_of_nonneg_right hT ht]

variable {ι : Type*}

private theorem five_large (s : Finset ι) (w : ι → ℝ) (T t : ℝ)
    (hn : (s.card : ℝ) = 5) (hS : ∑ i ∈ s, (w i - 1/5) = -t)
    (hT : ∑ i ∈ s, (w i - 1/5)^2 = T) :
    T/5 - 4/5*(√T)^3 - 9/25*T*t ≤ ∑ i ∈ s, w i * (w i - 1/5)^2 := by
  have hT0 : 0 ≤ T := hT ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hsq := Real.sq_sqrt hT0
  have h : 0 ≤ ∑ i ∈ s, (w i * (w i - 1/5)^2 +
      (3/5*√T - 1/5)*(w i - 1/5)^2 - 9/25*T*(w i - 1/5) + (√T)^3/25) := by
    apply sum_nonneg
    intro i hi
    have hsingle : (w i - 1/5)^2 ≤ T := by
      rw [← hT]
      exact single_le_sum (f := fun j => (w j - 1/5)^2) (fun j _ => sq_nonneg _) hi
    have hpos : 0 ≤ w i - 1/5 + √T := by nlinarith [Real.sqrt_nonneg T]
    have he : 9/25*T*(w i - 1/5) = 9/25*(√T)^2*(w i - 1/5) := by rw [hsq]
    rw [he]
    linarith [mul_nonneg hpos (sq_nonneg (w i - 1/5 - √T/5))]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hT, hS,
    sum_const, nsmul_eq_mul, hn] at h
  have hc : (√T)^3 = T*√T := by rw [pow_succ, hsq]
  linarith



/-- Cardinality-free cubic penalty. No extremal probability theorem is assumed. -/
theorem moment (s : Finset ι) (w : ι → ℝ) (d : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1)
    (h2 : ∑ i ∈ s, (w i)^2 = d + 1/5) (hd : 0 ≤ d) (hu : d ≤ 1/40) :
    7/40*d - 7*d^2 ≤ ∑ i ∈ s, w i * (w i - 1/5)^2 := by
  let A := s.filter (fun i => 1/20 ≤ w i)
  let B := s.filter (fun i => ¬ 1/20 ≤ w i)
  let t := ∑ i ∈ B, w i
  let T := ∑ i ∈ A, (w i - 1/5)^2
  have split (f : ι → ℝ) : ∑ i ∈ A, f i + ∑ i ∈ B, f i = ∑ i ∈ s, f i :=
    sum_filter_add_sum_filter_not s (fun i => 1/20 ≤ w i) f
  have hmass : (∑ i ∈ A, w i) + t = 1 := (split w).trans h1
  have hsumsq : (∑ i ∈ A, (w i)^2) + ∑ i ∈ B, (w i)^2 = d + 1/5 :=
    (split (fun i => (w i)^2)).trans h2
  have hsmall (i : ι) (hi : i ∈ B) : 0 ≤ w i ∧ w i < 1/20 :=
    ⟨hw i (mem_filter.mp hi).1, lt_of_not_ge (mem_filter.mp hi).2⟩
  have ht : 0 ≤ t := sum_nonneg fun i hi => (hsmall i hi).1
  have hts : (∑ i ∈ B, (w i)^2) ≤ 1/20*t := by
    unfold t
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hsmall i hi).2.le (hsmall i hi).1
  have htq : 9/400*t ≤ ∑ i ∈ B, w i * (w i - 1/5)^2 := by
    unfold t
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm (9/400 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(hsmall i hi).2]) (hsmall i hi).1
  have hTq : 1/20*T ≤ ∑ i ∈ A, w i * (w i - 1/5)^2 := by
    unfold T
    rw [mul_sum]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (sq_nonneg _)
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  rw [← split]
  by_contra! h
  have hupper : 7/40*d - 7*d^2 ≤ 7/6400 := by nlinarith [sq_nonneg (d - 1/80)]
  have htmax : t ≤ 49/1000 := by linarith
  have hTmax : T ≤ 11/500 := by linarith
  have hexp : T = (∑ i ∈ A, (w i)^2) - 2/5*(∑ i ∈ A, w i) + (A.card : ℝ)/25 := by
    unfold T
    have hi (i : ι) : (w i - 1/5)^2 = (w i)^2 - 2/5*w i + 1/25 := by ring
    simp_rw [hi, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  have hmin : 5 ≤ A.card := by
    by_contra! hl
    have hc : (A.card : ℝ) ≤ 4 := by exact_mod_cast (show A.card ≤ 4 by omega)
    have hz := sum_nonneg (s := A) (f := fun i => (w i)^2 - 19/40*w i + (19/80)^2)
      (fun i _ => by nlinarith [sq_nonneg (w i - 19/80)])
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hz
    have hb : 0 ≤ ∑ i ∈ B, (w i)^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hmax : A.card ≤ 5 := by
    by_contra! hl
    have hc : (6 : ℝ) ≤ A.card := by exact_mod_cast (show 6 ≤ A.card by omega)
    linarith
  have hn : (A.card : ℝ) = 5 := by exact_mod_cast (le_antisymm hmax hmin)
  have hdT : d ≤ T := by linarith
  have hsum : ∑ i ∈ A, (w i - 1/5) = -t := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hn]
    linarith
  linarith [five_large A w T t hn hsum rfl, small_tail hd hdT hTmax ht]

#print axioms moment

end Five
