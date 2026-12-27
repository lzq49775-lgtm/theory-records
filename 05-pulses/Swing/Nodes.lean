import Swing.Shifted
import Swing.Cycling

/-! Alternating extrapolation weights. The Chebyshev extrema may include
endpoints. Their images under the inward affine map are strictly physical. -/
noncomputable section
open Polynomial Polynomial.Chebyshev Set
open scoped Real
namespace PulseThermal.Swing.Cycle

def angle (n i : ℕ) : ℝ := (i:ℝ) * π / n
def node (n i : ℕ) := (Real.cos (angle n i) - 1) / 2
def path (n : ℕ) := Finset.range (n+1)
def multiplier (n : ℕ) (c : ℝ) (i : ℕ) :=
  (Lagrange.basis (path n) (node n) i).eval c

variable {n i j : ℕ} {c h : ℝ}

theorem node_box (n i : ℕ) : node n i ∈ Icc (-1:ℝ) 0 := by
  unfold node
  constructor <;> linarith only [(abs_le.mp (Real.abs_cos_le_one (angle n i))).1,
    (abs_le.mp (Real.abs_cos_le_one (angle n i))).2]

theorem angle_mem (hn : 0 < n) (hi : i ∈ path n) : angle n i ∈ Icc (0:ℝ) π := by
  have h : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  unfold angle
  exact ⟨by positivity,(div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right h Real.pi_pos.le])⟩

theorem anti (hn : 0 < n) : StrictAntiOn (node n) (path n : Set ℕ) := by
  intro i hi j hj hij
  have hh : angle n i < angle n j :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos)
      (by positivity)
  have h := Real.strictAntiOn_cos (angle_mem hn hi) (angle_mem hn hj) hh
  unfold node
  linarith only [h]

theorem ripple (hn : 0 < n) (i : ℕ) : H n (node n i) = (-1:ℝ)^i := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [H_eq,show 1+2*(node n i)=Real.cos (angle n i) by unfold node; ring,T_real_cos]
  have h : ((n:ℤ):ℝ) * angle n i = (i:ℝ)*π := by
    unfold angle
    push_cast
    field_simp
  rw [h]
  simpa only [sub_zero,Real.cos_zero,mul_one] using Real.cos_nat_mul_pi_sub 0 i

theorem interpolate (hn : 0 < n) (c : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∑ i ∈ path n, multiplier n c i * p.eval (node n i) = p.eval c := by
  have h : p.degree < ((path n).card:WithBot ℕ) := by
    apply (degree_le_of_natDegree_le hp).trans_lt
    rw [path,Finset.card_range]
    exact_mod_cast Nat.lt_succ_self n
  have he := congrArg (fun r : ℝ[X] => r.eval c)
    (Lagrange.eq_interpolate (s:=path n) (v:=node n) (anti hn).injOn h)
  simp only [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C] at he
  rw [he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem sign_multiplier (hn : 0 < n) (hc : 1 ≤ c) (hi : i ∈ path n) :
    |multiplier n c i| = multiplier n c i * (-1:ℝ)^i := by
  let F (j : ℕ) := (node n i - node n j)⁻¹ * (c-node n j)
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
    have h := anti hn hi h4 hij
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h.le))
      (sub_nonneg.mpr ((node_box _ _).2.trans (zero_le_one.trans hc)))
  have far : 0 ≤ ∏ j ∈ Finset.range i, -F j := by
    apply Finset.prod_nonneg
    intro j hj
    have hjn := (Finset.mem_erase.mp (sub hj)).2
    have h := anti hn hjn hi (Finset.mem_range.mp hj)
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (sub_nonpos.mpr h.le))
      (sub_nonneg.mpr ((node_box _ _).2.trans (zero_le_one.trans hc))))
  have e : multiplier n c i = ∏ j ∈ s, F j := by
    simp only [multiplier,Lagrange.basis,eval_prod,Lagrange.basisDivisor,eval_mul,eval_C,
      eval_sub,eval_X,s,F]
  have hsign : 0 ≤ multiplier n c i * (-1:ℝ)^i := by
    rw [e,← Finset.prod_sdiff sub]
    rw [Finset.prod_neg,Finset.card_range] at far
    convert mul_nonneg near far using 1
    ring
  rw [← abs_of_nonneg hsign,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one]

theorem weight_total (hn : 0 < n) (c : ℝ) : ∑ i ∈ path n, multiplier n c i = 1 := by
  simpa only [eval_one,mul_one] using interpolate hn c (p:=1) (by simp)

theorem weight_variation (hn : 0 < n) (hc : 1 ≤ c) :
    ∑ i ∈ path n, |multiplier n c i| = H n c := by
  rw [H,← interpolate hn c (p_degree n)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sign_multiplier hn hc hi,← ripple hn]
  rfl

def location (n : ℕ) (h : ℝ) (i : ℕ) := h - (1-2*h)*node n i
def outside (h : ℝ) := (1+h)/(1-2*h)

theorem inward (hh : h ∈ Ioo (0:ℝ) (1/2)) (n i : ℕ) : location n h i ∈ OpenUnit := by
  have ha : 0 < 1-2*h := by linarith [hh.2]
  have hb := node_box n i
  unfold location
  constructor <;> nlinarith [hb.1,hb.2,hh.1]

theorem outside_one (hh : h ∈ Ioo (0:ℝ) (1/2)) : 1 ≤ outside h := by
  rw [outside,le_div_iff₀ (by linarith [hh.2] : 0 < 1-2*h)]
  linarith [hh.1]

theorem cancellation (hn : 0 < n) (hh : h ∈ Ioo (0:ℝ) (1/2)) {k : ℕ} (hk : k < n) :
    ∑ i ∈ path n, multiplier n (outside h) i * shape k (location n h i) = 0 := by
  let p : ℝ[X] := C (1-2*h)*X-C h
  have hd : p.natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C_mul_X _ (by linarith [hh.2] : 1-2*h ≠ 0),natDegree_C]
    decide
  have hp : (1-p^(k+1)).natDegree ≤ n := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one,natDegree_pow]
    exact max_le (Nat.zero_le _) ((Nat.mul_le_mul_left _ hd).trans (by simpa using hk))
  have e : p.eval (outside h) = 1 := by
    simp only [p,outside,eval_sub,eval_mul,eval_X,eval_C]
    rw [mul_div_cancel₀ _ (by linarith [hh.2] : 1-2*h≠0)]
    ring
  have hd' := interpolate hn (outside h) hp
  rw [eval_sub,eval_one,eval_pow,e,one_pow,sub_self] at hd'
  refine Eq.trans (Finset.sum_congr rfl ?_) hd'
  intro i _
  simp only [p,eval_sub,eval_mul,eval_pow,eval_C,eval_one,eval_X,shape,location,neg_sub]

end PulseThermal.Swing.Cycle
