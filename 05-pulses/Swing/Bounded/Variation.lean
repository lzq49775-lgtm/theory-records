import Swing.Bounded.Transport

/-! Complementarity identifies the exact mass of the negative part at
the limiting knot locations. No sign assumptions are needed for positive
shrinkage. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Bounded

variable {n i : ℕ} {z : Point} {d M L j m : ℝ}

def negative (n : ℕ) (z : Point) (d j m h : ℝ) :=
  ∑ i ∈ path n, (|signed n z d j m h i| - signed n z d j m h i)/2

theorem continuous_negative (n : ℕ) (z : Point) (d j m : ℝ) :
    ContinuousAt (negative n z d j m) 0 := by
  unfold negative
  generalize path n = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h := continuous_signed n z d j m a
    exact ((h.abs.sub h).div_const 2).add ih

theorem at_knot (hn : 3 ≤ n) (hz : regular z) {k : ℕ} (hk : k ∈ path n) (i : ℕ) :
    lambda n z (knots n z k) i = if i = k then 1 else 0 := by
  unfold lambda
  split
  next h => subst i; exact Lagrange.eval_basis_self (knot_anti hn hz).injOn hk
  next h => exact Lagrange.eval_basis_of_ne h hk

theorem at_zero (hn : 3 ≤ n) (hz : regular z) (d j m : ℝ) (i : ℕ) :
    signed n z d j m 0 i = 2*j*mult n z i +
      (4*d-2*m)*(if i = 0 then 1 else 0) + 2*m*(if i = n then 1 else 0) := by
  have h1 := at_knot hn hz (show 0 ∈ path n by simp [path]) i
  have h2 := at_knot hn hz (show n ∈ path n by simp [path]) i
  rw [show knots n z 0=0 by simp [knots]] at h1
  rw [end_knot (by omega : 0 < n)] at h2
  simp only [signed,coordAt,mul_zero,sub_zero,add_zero,div_one,h1,h2]
  rfl

theorem aligned (hn : 3 ≤ n) (ho : Odd n) (hc : Conditions n d M j z m)
    (hj : 0 < j) (hi : i ∈ path n) :
    |signed n z d j m 0 i| = signed n z d j m 0 i * (poly n z).eval (knots n z i) := by
  have h : 0 < n := by omega
  by_cases h0 : i=0
  · subst i
    have eq : signed n z d j m 0 0 = 2*first n d m j z := by
      rw [at_zero hn hc.reg,if_pos rfl,if_neg h.ne,first]
      ring
    rw [eq,abs_of_nonneg (mul_nonneg (by norm_num) hc.f),
      show knots n z 0 = 0 by simp [knots],poly_zero hn hc.reg.1]
    linarith only [hc.tightF]
  by_cases he : i=n
  · subst i
    have eq : signed n z d j m 0 n = -2*last n m j z := by
      rw [at_zero hn hc.reg,if_neg h.ne',if_pos rfl,last]
      ring
    rw [eq,abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hc.g),
      end_knot h,poly_end hn ho hc.reg.1]
    linarith only [hc.tightG]
  have ht := Finset.mem_range.mp hi
  have hm : i ∈ Drift.inner n := Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [at_zero hn hc.reg,if_neg h0,if_neg he,mul_zero,mul_zero,add_zero,add_zero,
    at_inner hm,contact hn,abs_mul,abs_of_pos (by positivity : 0 < 2*j),mult_sign hn hc.reg hi]
  ring

theorem variation (hn : 3 ≤ n) (ho : Odd n) (hc : Conditions n d M j z m)
    (hj : 0 < j) (he : j = objective n d M L z) :
    ∑ i ∈ path n, |signed n z d j m 0 i| = 2*L + 2*j + 4*d := by
  have eq := obj_eq hn z d M L
  rw [← he,cost] at eq
  rw [Finset.sum_congr rfl (fun i hi => aligned hn ho hc hj hi),signed_eval hn hc.reg _ _ _ _ (deg n z)]
  simp only [coordAt,mul_zero,sub_zero,add_zero,div_one,poly_zero hn hc.reg.1,
    poly_end hn ho hc.reg.1]
  unfold height at eq
  linarith only [hc.slack,eq]

theorem negative_eq (hn : 3 ≤ n) (ho : Odd n) (hc : Conditions n d M j z m)
    (hj : 0 < j) (he : j = objective n d M L z) : negative n z d j m 0 = L := by
  simp only [negative,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_sub_distrib,variation hn ho hc hj he,mass hn hc.reg]
  ring

end PulseThermal.Swing.Cycle.Bounded
