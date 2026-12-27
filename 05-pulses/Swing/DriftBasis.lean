import Swing.DriftNodes

/-! Signs of interpolation weights and coefficients. All knots are
nonpositive, so the numerator factors have nonnegative coefficients. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Drift

def fraction (n : ℕ) (a : ℝ) (i : ℕ) :=
  ∏ j ∈ (path n).erase i, (knots n a i - knots n a j)⁻¹

def numerator (n : ℕ) (a : ℝ) (i : ℕ) : ℝ[X] :=
  ∏ j ∈ (path n).erase i, (X-C (knots n a j))

def mult (n : ℕ) (a : ℝ) (i : ℕ) :=
  (Lagrange.basis (path n) (knots n a) i).eval 1

variable {n i : ℕ} {a : ℝ}

theorem path_eq (hn : 0 < n) : path n = insert 0 (insert n (inner n)) := by
  ext i
  simp only [path,inner,Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
  omega

theorem split_path (hn : 0 < n) (f : ℕ → ℝ) :
    ∑ i ∈ path n, f i = f 0 + (f n + ∑ i ∈ inner n, f i) := by
  rw [path_eq hn,Finset.sum_insert (by simp [inner,hn.ne]),Finset.sum_insert (by simp [inner])]

theorem knot_nonpos (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) (hi : i ∈ path n) :
    knots n a i ≤ 0 := by
  by_cases he : i=0
  · simp [knots,he]
  · have h0 : 0 ∈ path n := Finset.mem_range.mpr (by omega)
    have h := knot_anti hn ha h0 hi (show 0 < i by omega)
    simpa [knots] using h.le

theorem basis_eq (n : ℕ) (a : ℝ) (i : ℕ) :
    Lagrange.basis (path n) (knots n a) i = C (fraction n a i) * numerator n a i := by
  simp only [Lagrange.basis,Lagrange.basisDivisor,Finset.prod_mul_distrib,
    numerator,fraction,map_prod]

theorem fraction_sign (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) (hi : i ∈ path n) :
    0 ≤ fraction n a i * (-1:ℝ)^i := by
  let F := fun j => (knots n a i - knots n a j)⁻¹
  let s := (path n).erase i
  have sub : Finset.range i ⊆ s := by
    intro t ht
    have hti := Finset.mem_range.mp ht
    exact Finset.mem_erase.mpr ⟨hti.ne,Finset.mem_range.mpr (hti.trans (Finset.mem_range.mp hi))⟩
  have near : 0 ≤ ∏ j ∈ s \ Finset.range i, F j := by
    apply Finset.prod_nonneg
    intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨h3,h4⟩ := Finset.mem_erase.mp h1
    have hij : i < j := lt_of_le_of_ne (le_of_not_gt (mt Finset.mem_range.mpr h2)) (Ne.symm h3)
    exact inv_nonneg.mpr (sub_nonneg.mpr (knot_anti hn ha hi h4 hij).le)
  have far : 0 ≤ ∏ j ∈ Finset.range i, -F j := by
    apply Finset.prod_nonneg
    intro j hj
    have hjn := (Finset.mem_erase.mp (sub hj)).2
    exact neg_nonneg.mpr (inv_nonpos.mpr
      (sub_nonpos.mpr (knot_anti hn ha hjn hi (Finset.mem_range.mp hj)).le))
  change 0 ≤ (∏ j ∈ s, F j) * (-1:ℝ)^i
  rw [← Finset.prod_sdiff sub]
  rw [Finset.prod_neg,Finset.card_range] at far
  convert mul_nonneg near far using 1
  ring

theorem mult_sign (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) (hi : i ∈ path n) :
    |mult n a i| = mult n a i * (-1:ℝ)^i := by
  have h : 0 ≤ (numerator n a i).eval 1 := by
    simp only [numerator,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_nonneg (fun _ hj => sub_nonneg.mpr
      ((knot_nonpos hn ha (Finset.mem_erase.mp hj).2).trans zero_le_one))
  have hp : 0 ≤ mult n a i * (-1:ℝ)^i := by
    rw [mult,basis_eq,eval_mul,eval_C,mul_right_comm]
    exact mul_nonneg (fraction_sign hn ha hi) h
  rw [← abs_of_nonneg hp,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]

theorem positive_product (f : ℕ → ℝ) (s : Finset ℕ) (hf : ∀ i ∈ s, f i ≤ 0) (k : ℕ) :
    0 ≤ (∏ i ∈ s, (X-C (f i))).coeff k := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [coeff_one]; split <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,coeff_mul]
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (ih
      (fun _ h => hf _ (Finset.mem_insert_of_mem h)) _)
    rw [coeff_sub,coeff_X,coeff_C]
    have h := hf i (Finset.mem_insert_self ..)
    split_ifs <;> linarith

theorem basis_coeff (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) (hi : i ∈ path n)
    {b : ℝ} (hb : |b| ≤ 1) (k : ℕ) :
    0 ≤ (C ((-1:ℝ)^i-b)*Lagrange.basis (path n) (knots n a) i).coeff k := by
  rw [basis_eq,coeff_C_mul,coeff_C_mul,← mul_assoc]
  have h := fraction_sign hn ha hi
  have h1 : 0 ≤ ((-1:ℝ)^i-b)*fraction n a i := by
    have ht := mul_le_mul_of_nonneg_right
      (show b*(-1:ℝ)^i ≤ 1 from (le_abs_self _).trans (by
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]; exact hb)) h
    have he : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
    linarith only [ht,h,congrArg (fun x => b*fraction n a i*x) he]
  exact mul_nonneg h1 (positive_product _ _ (fun _ hj => knot_nonpos hn ha
    (Finset.mem_erase.mp hj).2) _)

theorem interpolation (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n))
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    p = ∑ i ∈ path n, C (p.eval (knots n a i)) * Lagrange.basis (path n) (knots n a) i := by
  have h : p.degree < ((path n).card:WithBot ℕ) := by
    apply (degree_le_of_natDegree_le hp).trans_lt
    rw [path,Finset.card_range]
    exact_mod_cast Nat.lt_succ_self n
  rw [← Lagrange.interpolate_apply]
  exact Lagrange.eq_interpolate (knot_anti hn ha).injOn h

theorem at_one (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n))
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (∑ i ∈ path n, mult n a i * p.eval (knots n a i)) = p.eval 1 := by
  have h := congrArg (fun r : ℝ[X] => r.eval 1) (interpolation hn ha hp)
  simp only [eval_finset_sum,eval_mul,eval_C] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end PulseThermal.Swing.Cycle.Drift
