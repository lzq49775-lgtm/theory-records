import Swing.Bounded.Nodes

/-! Signs of interpolation weights and coefficients. All knots are
nonpositive, so the numerator factors have nonnegative coefficients. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Bounded

def fraction (n : ℕ) (z : Point) (i : ℕ) :=
  ∏ j ∈ (path n).erase i, (knots n z i - knots n z j)⁻¹

def numerator (n : ℕ) (z : Point) (i : ℕ) : ℝ[X] :=
  ∏ j ∈ (path n).erase i, (X-C (knots n z j))

def mult (n : ℕ) (z : Point) (i : ℕ) :=
  (Lagrange.basis (path n) (knots n z) i).eval 1

variable {n i : ℕ} {z : Point}

theorem knot_nonpos (hn : 3 ≤ n) (hz : regular z) (hi : i ∈ path n) :
    knots n z i ≤ 0 := (knot_box hn hz hi).2

theorem basis_eq (n : ℕ) (z : Point) (i : ℕ) :
    Lagrange.basis (path n) (knots n z) i = C (fraction n z i) * numerator n z i := by
  simp only [Lagrange.basis,Lagrange.basisDivisor,Finset.prod_mul_distrib,
    numerator,fraction,map_prod]

theorem fraction_sign (hn : 3 ≤ n) (hz : regular z) (hi : i ∈ path n) :
    0 ≤ fraction n z i * (-1:ℝ)^i := by
  let F := fun j => (knots n z i - knots n z j)⁻¹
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
    exact inv_nonneg.mpr (sub_nonneg.mpr (knot_anti hn hz hi h4 hij).le)
  have far : 0 ≤ ∏ j ∈ Finset.range i, -F j := by
    apply Finset.prod_nonneg
    intro j hj
    have hjn := (Finset.mem_erase.mp (sub hj)).2
    exact neg_nonneg.mpr (inv_nonpos.mpr
      (sub_nonpos.mpr (knot_anti hn hz hjn hi (Finset.mem_range.mp hj)).le))
  change 0 ≤ (∏ j ∈ s, F j) * (-1:ℝ)^i
  rw [← Finset.prod_sdiff sub]
  rw [Finset.prod_neg,Finset.card_range] at far
  convert mul_nonneg near far using 1
  ring

theorem mult_sign (hn : 3 ≤ n) (hz : regular z) (hi : i ∈ path n) :
    |mult n z i| = mult n z i * (-1:ℝ)^i := by
  have h : 0 ≤ (numerator n z i).eval 1 := by
    simp only [numerator,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_nonneg (fun _ hj => sub_nonneg.mpr
      ((knot_nonpos hn hz (Finset.mem_erase.mp hj).2).trans zero_le_one))
  have hp : 0 ≤ mult n z i * (-1:ℝ)^i := by
    rw [mult,basis_eq,eval_mul,eval_C,mul_right_comm]
    exact mul_nonneg (fraction_sign hn hz hi) h
  rw [← abs_of_nonneg hp,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]


theorem basis_coeff (hn : 3 ≤ n) (hz : regular z) (hi : i ∈ path n)
    {b : ℝ} (hb : 0 ≤ b * (-1:ℝ)^i) (k : ℕ) :
    0 ≤ (C b*Lagrange.basis (path n) (knots n z) i).coeff k := by
  rw [basis_eq,coeff_C_mul,coeff_C_mul,← mul_assoc]
  have h := fraction_sign hn hz hi
  have h1 : 0 ≤ b*fraction n z i := by
    have ht := mul_nonneg hb h
    have he : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
    linarith only [ht,congrArg (fun x => b*fraction n z i*x) he]
  exact mul_nonneg h1 (Drift.positive_product _ _ (fun _ hj => knot_nonpos hn hz
    (Finset.mem_erase.mp hj).2) _)

theorem interpolation (hn : 3 ≤ n) (hz : regular z)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    p = ∑ i ∈ path n, C (p.eval (knots n z i)) * Lagrange.basis (path n) (knots n z) i := by
  have h : p.degree < ((path n).card:WithBot ℕ) := by
    apply (degree_le_of_natDegree_le hp).trans_lt
    rw [path,Finset.card_range]
    exact_mod_cast Nat.lt_succ_self n
  rw [← Lagrange.interpolate_apply]
  exact Lagrange.eq_interpolate (knot_anti hn hz).injOn h

def lambda (n : ℕ) (z : Point) (x : ℝ) (i : ℕ) :=
  (Lagrange.basis (path n) (knots n z) i).eval x

theorem evaluate (hn : 3 ≤ n) (hz : regular z) (x : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (∑ i ∈ path n, lambda n z x i * p.eval (knots n z i)) = p.eval x := by
  have h := congrArg (fun r : ℝ[X] => r.eval x) (interpolation hn hz hp)
  simp only [eval_finset_sum,eval_mul,eval_C] at h
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem mult_form (n i : ℕ) (z : Point) :
    mult n z i = ∏ j ∈ (path n).erase i, (1-knots n z j)/(knots n z i-knots n z j) := by
  simp only [mult,Lagrange.basis,eval_prod,Lagrange.basisDivisor,eval_mul,eval_C,
    eval_sub,eval_X,div_eq_mul_inv]
  exact Finset.prod_congr rfl fun _ _ => mul_comm _ _

theorem mult_zero (hn : 3 ≤ n) (z : Point) :
    mult n z 0 = 2 * (productAt n z 1 / productAt n z 0) := by
  have h : 0 < n := by omega
  have hs : (path n).erase 0 = insert n (Drift.inner n) := by
    ext i
    simp only [Finset.mem_erase,path,Drift.inner,Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
    omega
  rw [mult_form,hs,Finset.prod_insert (by simp [Drift.inner]),end_knot h,
    show knots n z 0 = 0 by simp [knots],show ((1:ℝ)- -1)/(0- -1)=2 by norm_num]
  congr 1
  rw [productAt,productAt,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i hi => by rw [at_inner hi]

theorem mult_last (hn : 3 ≤ n) (z : Point) :
    mult n z n = -(productAt n z 1 / productAt n z (-1)) := by
  have h : 0 < n := by omega
  have hs : (path n).erase n = insert 0 (Drift.inner n) := by
    ext i
    simp only [Finset.mem_erase,path,Drift.inner,Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
    omega
  rw [mult_form,hs,Finset.prod_insert (by simp [Drift.inner]),end_knot h,
    show knots n z 0 = 0 by simp [knots],show ((1:ℝ)-0)/(-1-0)= -1 by norm_num,neg_one_mul]
  congr 1
  rw [productAt,productAt,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i hi => by rw [at_inner hi]


end PulseThermal.Swing.Cycle.Bounded
