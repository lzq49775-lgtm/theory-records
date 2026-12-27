import Swing.Bounded.Conditions

/-! Three simultaneous polynomial evaluations give a signed discrete
spectrum. Shrinking the knot interval makes every pole strictly physical
without changing a single prescribed observation difference. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Bounded

def coordAt (h x : ℝ) := (x+h)/(1-2*h)
def pole (n : ℕ) (z : Point) (h : ℝ) (i : ℕ) := h - (1-2*h)*knots n z i
def signed (n : ℕ) (z : Point) (d j m h : ℝ) (i : ℕ) :=
  2*j*lambda n z (coordAt h 1) i +
  (4*d-2*m)*lambda n z (coordAt h 0) i + 2*m*lambda n z (coordAt h (-1)) i

variable {n i : ℕ} {z : Point} {h : ℝ}

theorem physical (hn : 3 ≤ n) (hz : regular z) (hi : i ∈ path n)
    (hh : h ∈ Ioo (0:ℝ) (1/2)) : pole n z h i ∈ OpenUnit := by
  have ha : 0 < 1-2*h := by linarith only [hh.2]
  have hb := knot_box hn hz hi
  unfold pole
  constructor <;> linarith only [hh.1,mul_le_mul_of_nonneg_left hb.1 ha.le,
    mul_le_mul_of_nonneg_left hb.2 ha.le]

theorem signed_eval (hn : 3 ≤ n) (hz : regular z) (d j m h : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∑ i ∈ path n, signed n z d j m h i * p.eval (knots n z i) =
      2*j*p.eval (coordAt h 1) + (4*d-2*m)*p.eval (coordAt h 0) +
        2*m*p.eval (coordAt h (-1)) := by
  simp only [signed,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    evaluate hn hz _ hp]

theorem mass (hn : 3 ≤ n) (hz : regular z) (d j m h : ℝ) :
    ∑ i ∈ path n, signed n z d j m h i = 2*j+4*d := by
  have e := signed_eval hn hz d j m h (p:=1) (by simp)
  simp only [eval_one,mul_one] at e
  rw [e]
  ring

theorem prescribed (hn : 3 ≤ n) (hz : regular z) (d j m : ℝ)
    (hh : h ∈ Ioo (0:ℝ) (1/2)) {k : ℕ} (hk : k < n) :
    ∑ i ∈ path n, signed n z d j m h i * shape k (pole n z h i) =
      4*d-(-2*m)*(-1:ℝ)^k := by
  let p : ℝ[X] := C (1-2*h)*X-C h
  have hd : p.natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C_mul_X _ (by linarith [hh.2] : 1-2*h ≠ 0),natDegree_C]
    decide
  have hp : (1-p^(k+1)).natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one,natDegree_pow]
    exact max_le (Nat.zero_le _) ((Nat.mul_le_mul_left _ hd).trans (by simpa using hk))
  have e (x : ℝ) : p.eval (coordAt h x) = x := by
    simp only [p,coordAt,eval_sub,eval_mul,eval_X,eval_C]
    rw [mul_div_cancel₀ _ (by linarith [hh.2] : 1-2*h≠0)]
    ring
  have h1 := signed_eval hn hz d j m h hp
  simp only [eval_sub,eval_one,eval_pow,e,one_pow,zero_pow (Nat.succ_ne_zero k)] at h1
  refine Eq.trans (Finset.sum_congr rfl (g:=fun i => signed n z d j m h i *
    (1-(p.eval (knots n z i))^(k+1))) ?_) ?_
  · intro i _
    simp only [p,eval_sub,eval_mul,eval_C,eval_X,shape,pole,neg_sub]
  rw [h1,pow_succ]
  ring

theorem continuous_lambda (n : ℕ) (z : Point) (i : ℕ) :
    Continuous (fun x => lambda n z x i) := by
  simp only [lambda,basis_eq,eval_mul,eval_C,numerator,eval_prod,eval_sub,eval_X]
  apply continuous_const.mul
  exact continuous_finset_prod _ (fun _ _ => continuous_id.sub continuous_const)

theorem continuous_signed (n : ℕ) (z : Point) (d j m : ℝ) (i : ℕ) :
    ContinuousAt (fun h => signed n z d j m h i) 0 := by
  have hc (x : ℝ) : ContinuousAt (fun h => lambda n z (coordAt h x) i) 0 := by
    apply (continuous_lambda n z i).continuousAt.comp
    exact (continuousAt_const.add continuousAt_id).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by norm_num)
  exact ((continuousAt_const.mul (hc 1)).add
    (continuousAt_const.mul (hc 0))).add (continuousAt_const.mul (hc (-1)))

end PulseThermal.Swing.Cycle.Bounded
