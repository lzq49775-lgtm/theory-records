import Stationary
import Batteries.Tactic.OpenPrivate
open private Five.Bridge.edge_square from Stationary

/-! Equality in the quadratic flow estimate makes every positive-current
step tight for the same potential, with a common signed scale. -/
noncomputable section
namespace Five.Bridge.Rigid
open Real Finset
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι] {f : ι → ι → ℝ} {z : ι → Pt}

def pos (f : ι → ι → ℝ) (i j : ι) := f j i < f i j

structure Tight (f : ι → ι → ℝ) (z : ι → Pt) : Prop where
  nn : ∀ i j, 0 ≤ f i j
  bal : balanced f
  nz : W f z ≠ 0
  eq : W f z ^ 2 = k0 * allMass z * D f z * sigmaPS f

lemma Tight.kpos (h : Tight f z) : 0 < k0 * allMass z := by
  have hn : 0 ≤ k0 * allMass z := mul_nonneg Five.Bridge.kpos.le
    (sum_nonneg (fun _ _ => norm2_nn _))
  rcases hn.eq_or_lt with he|hp
  · have ht := h.eq
    rw [← he,zero_mul,zero_mul] at ht
    exact absurd (sq_eq_zero_iff.mp ht) h.nz
  exact hp

private lemma edge_eq (a b v k d x y : ℝ) (ht : 0 < a+b)
    (hv : |v| ≤ √k * d) (hk : 0 < k) (hd : 0 ≤ d) (hy : 0 < y)
    (he : 2*x*y*((a-b)*v) = x^2 * eps a b + (y^2*k) * ((a+b) * d^2)) :
    x*(a-b) = y*(a+b)*v ∧ v^2 = k*d^2 := by
  have hs := (sq_le_sq₀ (abs_nonneg v) (mul_nonneg (Real.sqrt_nonneg _) hd)).mpr hv
  rw [sq_abs,mul_pow,Real.sq_sqrt hk.le] at hs
  have hq : (x*(a-b) - y*(a+b)*v)^2 + (y*(a+b))^2 * (k*d^2-v^2) = 0 := by
    unfold eps at he
    field_simp at he
    linarith only [he]
  have hp := pow_pos (mul_pos hy ht) 2
  have ht' := mul_nonneg hp.le (sub_nonneg.mpr hs)
  have hsq : (x*(a-b) - y*(a+b)*v)^2 = 0 :=
    le_antisymm (by linarith only [ht',hq]) (sq_nonneg _)
  rw [hsq,zero_add] at hq
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq),
    (sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hp.ne')).symm⟩

lemma edge_conditions (h : Tight f z) :
    ∃ u : ι → ℝ, ∀ i j, 0 < f i j + f j i →
      (2*W f z)*(f i j-f j i) = sigmaPS f * (f i j+f j i) * adjust z u i j ∧
      (adjust z u i j)^2 = k0 * allMass z * (len (z i) (z j))^2 := by
  let k := k0 * allMass z
  let x := 2*W f z
  let y := sigmaPS f
  obtain ⟨u,hu⟩ := polygon_potential z
  let lhs := fun i j => 2*x*y*((f i j-f j i)*adjust z u i j)
  let rhs := fun i j => x^2 * eps (f i j) (f j i) +
    (y^2*k) * ((f i j+f j i)*norm2 (z j-z i))
  have hle (i j : ι) : lhs i j ≤ rhs i j := by
    simpa only [lhs,rhs,len_sq] using Five.Bridge.edge_square _ _ (adjust z u i j) k _ x y
      (h.nn i j) (h.nn j i) (hu i j) h.kpos.le (len_nn _ _)
  have hsum : (∑ i, ∑ j, lhs i j) = ∑ i, ∑ j, rhs i j := by
    simp only [lhs,rhs,sum_add_distrib,← mul_sum,current_sum h.bal,traffic_sum]
    change 2*x*y*(2*W f z) = x^2*sigmaPS f + y^2*k*(4*D f z)
    dsimp [x,y,k]
    linarith only [congrArg (fun t : ℝ => t * sigmaPS f) h.eq]
  have hi := (sum_eq_sum_iff_of_le
    (fun i _ => sum_le_sum (fun j _ => hle i j))).mp hsum
  refine ⟨u,fun i j ht => ?_⟩
  have he := (sum_eq_sum_iff_of_le (fun j _ => hle i j)).mp (hi i (mem_univ _)) j (mem_univ _)
  have hy := ps_pos h.nn (current_exists h.bal h.nz)
  exact edge_eq _ _ _ _ _ x y ht (hu i j) h.kpos (len_nn _ _) hy (by rw [len_sq]; exact he)

theorem tight_steps (h : Tight f z) :
    ∃ (u : ι → ℝ) (s : ℝ), s^2 = k0 * allMass z ∧
      (∀ i j, pos f i j → 0 < len (z i) (z j) ∧ adjust z u i j = s * len (z i) (z j)) ∧
      (∀ i j, 0 < f i j → f i j = f j i → z i = z j) := by
  obtain ⟨u,hu⟩ := edge_conditions h
  obtain ⟨t,ht,hw⟩ : ∃ t : ℝ, t^2 = 1 ∧ 0 < t*W f z := by
    rcases lt_or_gt_of_ne h.nz with h'|h'
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,by norm_num,by linarith⟩
  have hy := ps_pos h.nn (current_exists h.bal h.nz)
  refine ⟨u,t*√(k0 * allMass z),by rw [mul_pow,ht,one_mul,Real.sq_sqrt h.kpos.le],?_,?_⟩
  · intro i j hij
    have hp : 0 < f i j + f j i :=
      add_pos_of_pos_of_nonneg ((h.nn j i).trans_lt hij) (h.nn j i)
    obtain ⟨ha,hb⟩ := hu i j hp
    have hv : 0 < t * adjust z u i j := by
      apply pos_of_mul_pos_right _ (mul_pos hy hp).le
      have he := congrArg (fun r : ℝ => t*r) ha
      have hh := mul_pos hw (sub_pos.mpr (show f j i < f i j from hij))
      dsimp at he
      linarith only [he,hh]
    have hv' : t*adjust z u i j = √(k0*allMass z) * len (z i) (z j) := by
      apply (sq_eq_sq₀ hv.le (mul_nonneg (Real.sqrt_nonneg _) (len_nn _ _))).mp
      rw [mul_pow,ht,one_mul,hb,mul_pow,Real.sq_sqrt h.kpos.le]
    refine ⟨?_,?_⟩
    · rw [hv'] at hv
      exact pos_of_mul_pos_right hv (Real.sqrt_nonneg _)
    · rw [mul_assoc,← hv',← mul_assoc,← sq,ht,one_mul]
  · intro i j hij he
    obtain ⟨ha,hb⟩ := hu i j (add_pos_of_pos_of_nonneg hij (h.nn j i))
    rw [he,sub_self,mul_zero] at ha
    have hv := (mul_eq_zero.mp ha.symm).resolve_left (mul_pos hy (add_pos (he ▸ hij) (he ▸ hij))).ne'
    by_contra hne
    rw [hv,zero_pow (by decide : 2 ≠ 0)] at hb
    exact (mul_pos h.kpos (pow_pos (len_pos hne) 2)).ne hb

end Five.Bridge.Rigid
