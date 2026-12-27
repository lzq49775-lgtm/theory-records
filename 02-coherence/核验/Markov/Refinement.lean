import Markov

/-! A quantitative necessary condition for near equality. It bounds the
amplitude carried by states with invariant weights above the minimum. -/
noncomputable section
namespace Five.Bridge
open Finset
set_option maxHeartbeats 900000
variable {ι : Type*} [Fintype ι]
variable {μ : ι → ℝ} {k : ι → ι → ℝ} {z : ι → ℂ} {r ω p : ℝ}

theorem mode_mass (hk : ∀ i j, 0 ≤ k i j) (hμ : ∀ i, 0 < μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) :
    V μ z * ω^2 ≤ k0*r*sigmaPS (flow μ k) * allMass (xy z) := by
  have hf (i j : ι) : 0 ≤ flow μ k i j := mul_nonneg (hμ i).le (hk i j)
  have hu := current_bound hf hb (xy z)
  obtain ⟨hw,hd⟩ := spectral hb hm
  rw [hw,hd] at hu
  apply le_of_mul_le_mul_left _ (V_pos hμ hz)
  linarith only [hu]

theorem near_equality (hk : ∀ i j, 0 ≤ k i j)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) (hω : ω ≠ 0)
    {ε : ℝ} (hne : (1-ε)*(k0*r*sigmaPS (flow μ k)) ≤ p*ω^2) :
    (∑ i, (μ i - p)*norm2 (xy z i)) ≤ ε * V μ z := by
  have hμ (i : ι) := hp.trans_le (hl i)
  have h₁ := mul_le_mul_of_nonneg_left hne (V_pos hμ hz).le
  have h₂ := mul_le_mul_of_nonneg_left (mode_mass hk hμ hb hz hm) hp.le
  have hp' := (mul_pos hp (sq_pos_of_ne_zero hω)).trans_le (pseudo_mode hk hp hl hb hz hm hω).2
  have he : (∑ i, (μ i - p)*norm2 (xy z i)) = V μ z - p * allMass (xy z) := by
    simp only [sub_mul,sum_sub_distrib,V,allMass,mul_sum]
  rw [he]
  apply le_of_mul_le_mul_left _ hp'
  linarith only [h₁,h₂]

theorem equality_support (hk : ∀ i j, 0 ≤ k i j)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) (hω : ω ≠ 0)
    (he : p*ω^2 = k0*r*sigmaPS (flow μ k)) (i : ι) (hi : p < μ i) : z i = 0 := by
  have hu := near_equality hk hp hl hb hz hm hω (ε := 0) (by rw [he]; simp)
  rw [zero_mul] at hu
  have hle : (μ i-p)*norm2 (xy z i) ≤ 0 := (single_le_sum
    (f := fun j => (μ j-p)*norm2 (xy z j))
    (fun j _ => mul_nonneg (sub_nonneg.mpr (hl j)) (norm2_nn _)) (mem_univ i)).trans hu
  have hn : norm2 (xy z i) ≤ 0 := by
    by_contra! h
    exact not_le_of_gt (mul_pos (sub_pos.mpr hi) h) hle
  simp only [norm2,xy] at hn
  apply Complex.ext
  · simp only [Complex.zero_re]
    nlinarith [sq_nonneg (z i).im]
  · simp only [Complex.zero_im]
    nlinarith [sq_nonneg (z i).re]
end Five.Bridge
