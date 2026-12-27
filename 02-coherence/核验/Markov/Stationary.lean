import PathPotential
import Entropy

/-! Quadratic current bound for arbitrary planar readings and conservative
nonnegative flux. The pseudo-entropy bound permits one-way transitions. -/
noncomputable section
namespace Five.Bridge
open Real Finset
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι]
def balanced (f : ι → ι → ℝ) := ∀ i, (∑ j, f i j) = ∑ j, f j i

def W (f : ι → ι → ℝ) (z : ι → Pt) := ∑ i, ∑ j, f i j * wedge (z i) (z j)
def D (f : ι → ι → ℝ) (z : ι → Pt) := (∑ i, ∑ j, f i j * norm2 (z j-z i))/2

variable {f : ι → ι → ℝ}

lemma cancel (hb : balanced f) (u : ι → ℝ) :
    (∑ i, ∑ j, f i j * (u j - u i)) = 0 := by
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_comm]
  apply sub_eq_zero.mpr
  refine sum_congr rfl (fun i _ => ?_)
  simp only [← sum_mul,hb i]

def adjust (z : ι → Pt) (u : ι → ℝ) (i j : ι) := wedge (z i) (z j) + (u j - u i)

lemma current_sum (hb : balanced f) (z : ι → Pt) (u : ι → ℝ) :
    (∑ i, ∑ j, (f i j - f j i) * adjust z u i j) = 2 * W f z := by
  have h : (∑ i, ∑ j, f i j * adjust z u i j) = W f z := by
    simp only [adjust,mul_add,sum_add_distrib,cancel hb u,add_zero,W]
  have h' : (∑ i, ∑ j, f j i * adjust z u i j) = -W f z := by
    rw [sum_comm,← h]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    unfold adjust wedge
    ring
  simp only [sub_mul,sum_sub_distrib,h,h']
  ring

lemma traffic_sum (f : ι → ι → ℝ) (z : ι → Pt) :
    (∑ i, ∑ j, (f i j + f j i) * norm2 (z j-z i)) = 4 * D f z := by
  have h : (∑ i, ∑ j, f j i * norm2 (z j-z i)) =
      ∑ i, ∑ j, f i j * norm2 (z j-z i) := by
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [← len_sq, len_symm, len_sq]
  simp only [add_mul,sum_add_distrib,h,D]
  ring

private lemma edge_square (a b v k d x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : |v| ≤ √k * d) (hk : 0 ≤ k) (hd : 0 ≤ d) :
    2*x*y*((a-b)*v) ≤ x^2 * eps a b + (y^2*k) * ((a+b) * d^2) := by
  have hs := (sq_le_sq₀ (abs_nonneg v) (mul_nonneg (Real.sqrt_nonneg _) hd)).mpr hv
  rw [sq_abs,mul_pow,Real.sq_sqrt hk] at hs
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg y) (add_nonneg ha hb))
  have he : 2*x*y*((a-b)*v) ≤ x^2 * eps a b + (y^2*(a+b))*v^2 := by
    rcases (add_nonneg ha hb).eq_or_lt with h|h
    · have h1 : a = 0 := by linarith
      have h2 : b = 0 := by linarith
      simp [eps,h1,h2]
    · unfold eps
      field_simp
      rw [le_div_iff₀ h]
      linarith only [sq_nonneg (x*(a-b) - y*(a+b)*v)]
  linarith only [hm,he]

lemma current_exists (hb : balanced f) {z : ι → Pt} (hw : W f z ≠ 0) :
    ∃ i j, f i j ≠ f j i := by
  by_contra! h
  have he := current_sum hb z (fun _ => 0)
  have hz (i j : ι) : f i j - f j i = 0 := sub_eq_zero.mpr (h i j)
  simp only [hz,zero_mul,sum_const_zero] at he
  exact hw (by linarith)

lemma ps_pos (hf : ∀ i j, 0 ≤ f i j) (h : ∃ i j, f i j ≠ f j i) :
    0 < sigmaPS f := by
  have hn (i j : ι) : 0 ≤ eps (f i j) (f j i) :=
    div_nonneg (sq_nonneg _) (add_nonneg (hf i j) (hf j i))
  obtain ⟨i,j,hj⟩ := h
  have hp : 0 < f i j + f j i := by
    by_contra! h'
    exact hj (by linarith [hf i j,hf j i])
  exact sum_pos' (fun a _ => sum_nonneg (fun b _ => hn a b))
    ⟨i,mem_univ _,sum_pos' (fun b _ => hn i b)
      ⟨j,mem_univ _,div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hj)) hp⟩⟩

/-- An area-current estimate. Neither a Markov eigenmode nor a probability
normalization is required. -/
theorem current_bound (hf : ∀ i j, 0 ≤ f i j) (hb : balanced f) (z : ι → Pt) :
    W f z ^ 2 ≤ k0 * allMass z * D f z * sigmaPS f := by
  let k := k0 * allMass z
  have hk : 0 ≤ k := mul_nonneg kpos.le (sum_nonneg (fun _ _ => norm2_nn _))
  by_cases hw : W f z = 0
  · have hd : 0 ≤ D f z := div_nonneg
      (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hf i j) (norm2_nn _))
      (by norm_num)
    have hs : 0 ≤ sigmaPS f := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (add_nonneg (hf i j) (hf j i))
    rw [hw,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg hk hd) hs
  obtain ⟨u,hu⟩ := polygon_potential z
  have aux (x y : ℝ) :
      2*x*y*(2 * W f z) ≤ x^2 * sigmaPS f + (y^2*k) * (4 * D f z) := by
    rw [← current_sum hb z u,← traffic_sum f z,sigmaPS]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    simpa only [len_sq] using edge_square _ _ (adjust z u i j) k _ x y
      (hf i j) (hf j i) (hu i j) hk (len_nn _ _)
  have hs := ps_pos hf (current_exists hb hw)
  apply le_of_mul_le_mul_left _ hs
  change _ ≤ sigmaPS f * (k * D f z * sigmaPS f)
  linarith only [aux (2 * W f z) (sigmaPS f)]
end Five.Bridge
