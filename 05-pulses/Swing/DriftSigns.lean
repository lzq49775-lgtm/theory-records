import Swing.DriftBasis
import Swing.DriftCurve
import Swing.DriftUpper

/-! A positive filter for odd records. The terms at the two endpoints
vanish after subtracting the common endpoint value. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Drift

variable {n : ℕ} {a : ℝ}

theorem odd_ok (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioo 0 (gap n)) :
    Admissible n (curve n a) := by
  have hh : a ∈ Icc 0 (gap n) := ⟨ha.1.le,ha.2.le⟩
  refine ⟨curve_degree n a,curve_tie hn ho a,curve_bound hn hh,?_,curve_large hn hh⟩
  intro k
  let b := (curve n a).eval 0
  have hb : |b| ≤ 1 := curve_bound hn hh 0 ⟨by norm_num,le_rfl⟩
  have hd : (curve n a-C b).natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C]
    exact max_le (curve_degree n a) (Nat.zero_le n)
  have h := congrArg (fun r : ℝ[X] => r.coeff (k.val+1)) (interpolation hn ha hd)
  simp only [coeff_sub,coeff_C,if_neg (Nat.succ_ne_zero k.val),sub_zero,finset_sum_coeff] at h
  rw [h]
  apply Finset.sum_nonneg
  intro i hi
  rw [eval_sub,eval_C]
  by_cases h0 : i=0
  · subst i
    rw [show knots n a 0 = 0 from by simp [knots],show (curve n a).eval 0 = b from rfl,
      sub_self,map_zero,zero_mul,coeff_zero]
  by_cases he : i=n
  · subst i
    rw [end_knot (by omega : 0 < n),curve_tie hn ho,
      show (curve n a).eval 0 = b from rfl,sub_self,map_zero,zero_mul,coeff_zero]
  have ht := Finset.mem_range.mp hi
  have hm : i ∈ inner n := Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [at_inner hm,curve_contact hn hh]
  exact basis_coeff hn ha hi hb _

def excess (n : ℕ) (a : ℝ) := -mult n a 0 - mult n a n

theorem inner_mass (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) :
    ∑ i ∈ inner n, mult n a i = 1 + excess n a := by
  have h := at_one hn ha (p:=1) (by simp)
  simp only [Polynomial.eval_one,mul_one] at h
  rw [split_path (by omega : 0 < n)] at h
  unfold excess
  linarith only [h]

theorem inner_variation (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioo 0 (gap n)) :
    ∑ i ∈ inner n, |mult n a i| =
      (curve n a).eval 1 + excess n a * (curve n a).eval 0 := by
  have h := at_one hn ha (curve_degree n a)
  rw [split_path (by omega : 0 < n),show knots n a 0 = 0 by simp [knots],
    end_knot (by omega : 0 < n),curve_tie hn ho] at h
  have he : ∑ i ∈ inner n, |mult n a i| =
      ∑ i ∈ inner n, mult n a i * (curve n a).eval (knots n a i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [at_inner hi,curve_contact hn ⟨ha.1.le,ha.2.le⟩,mult_sign hn ha (interior_path hi)]
  rw [he,excess]
  linarith only [h]

theorem inner_motion (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) {k : ℕ} (hk : k < n) :
    ∑ i ∈ inner n, mult n a i * shape k (-site n a i) =
      excess n a - mult n a n * (-1:ℝ)^k := by
  have hd : ((1:ℝ[X])-X^(k+1)).natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one,natDegree_pow,natDegree_X,mul_one]
    exact max_le (Nat.zero_le _) hk
  have h := at_one hn ha hd
  rw [split_path (by omega : 0 < n),show knots n a 0 = 0 by simp [knots],
    end_knot (by omega : 0 < n)] at h
  simp only [eval_sub,eval_one,eval_pow,eval_X,zero_pow (Nat.succ_ne_zero k),one_pow,sub_zero,
    mul_one,sub_self] at h
  have he : ∑ i ∈ inner n, mult n a i * shape k (-site n a i) =
      ∑ i ∈ inner n, mult n a i * (1-knots n a i^(k+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [at_inner hi,shape,neg_neg]
  rw [pow_succ (-1:ℝ)] at h
  rw [he,excess]
  linarith only [h]

end PulseThermal.Swing.Cycle.Drift
