import Swing.Bounded.Basis

/-! A supporting plane from the interior alternation points. The proof
also gives the sign of every nonconstant readout coefficient. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Bounded

variable {n : ℕ} {y z : Point}

theorem coefficients (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) (k : Fin n) :
    0 ≤ (poly n z).coeff (k.val+1) := by
  have hd : (poly n z-C z.1).natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C]
    exact max_le (deg n z) (Nat.zero_le n)
  have h := congrArg (fun r : ℝ[X] => r.coeff (k.val+1)) (interpolation hn hz hd)
  simp only [coeff_sub,coeff_C,if_neg (Nat.succ_ne_zero k.val),sub_zero,finset_sum_coeff] at h
  rw [h]
  apply Finset.sum_nonneg
  intro i hi
  rw [eval_sub,eval_C]
  apply basis_coeff hn hz hi
  by_cases h0 : i=0
  · subst i
    rw [show knots n z 0 = 0 from by simp [knots],poly_zero hn hz.1,sub_self,zero_mul]
  by_cases he : i=n
  · subst i
    rw [end_knot (by omega : 0 < n),poly_end hn ho hz.1,ho.neg_one_pow]
    linarith only [hz.1.2.1]
  have ht := Finset.mem_range.mp hi
  have hm : i ∈ Drift.inner n := Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [at_inner hm,contact hn,sub_mul,← mul_pow,neg_mul_neg,one_mul,one_pow]
  have hh : |z.1| ≤ 1 := abs_le.mpr ⟨hz.1.1.trans hz.1.2.1,hz.1.2.2⟩
  apply sub_nonneg.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]
  exact hh

theorem support_id (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) (hy : y ∈ triangle) :
    height n y = mult n z 0 * y.1 + (mult n z n * y.2 +
      ∑ i ∈ Drift.inner n, mult n z i * (poly n y).eval (site n z i)) := by
  have h := evaluate hn hz 1 (deg n y)
  rw [Drift.split_path (by omega : 0 < n),show knots n z 0=0 by simp [knots],
    end_knot (by omega : 0 < n),poly_zero hn hy,poly_end hn ho hy] at h
  rw [height,← h]
  simp only [mult,lambda]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by rw [at_inner hi]

theorem support_eq (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) :
    height n z = mult n z 0 * z.1 + (mult n z n * z.2 +
      ∑ i ∈ Drift.inner n, |mult n z i|) := by
  rw [support_id hn ho hz hz.1]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by
    rw [contact hn,mult_sign hn hz (Drift.interior_path hi)]

theorem support (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) (hy : y ∈ triangle) :
    height n y - height n z ≤
      mult n z 0 * (y.1-z.1) + mult n z n * (y.2-z.2) := by
  have h : ∑ i ∈ Drift.inner n, mult n z i * (poly n y).eval (site n z i) ≤
      ∑ i ∈ Drift.inner n, |mult n z i| := by
    apply Finset.sum_le_sum
    intro i hi
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    obtain ⟨h1,h2⟩ := site_box hn hz hi
    exact mul_le_of_le_one_right (abs_nonneg _) (band hn y _ ⟨h1.le,h2.le⟩)
  linarith only [h,support_id hn ho hz hy,support_eq hn ho hz]

theorem mult_pos (hn : 3 ≤ n) (hz : regular z) : 0 < mult n z 0 := by
  rw [mult_zero hn]
  exact mul_pos (by norm_num) (div_pos (top hn z) (zero_pos hn hz))

theorem mult_neg (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) : mult n z n < 0 := by
  rw [mult_last hn]
  exact neg_neg_of_pos (div_pos (top hn z) (bottom hn ho hz))

end PulseThermal.Swing.Cycle.Bounded
