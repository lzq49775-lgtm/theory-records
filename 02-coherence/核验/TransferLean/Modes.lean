import Aggregation
import Markov

/-! Instantiation with the signed current, Dirichlet form, entropy and
backward modes of the existing Five.Bridge modules. No new definitions
of the underlying generator or its normalization are used. -/
noncomputable section
namespace RingTransfer
open Finset Five Five.Bridge
set_option maxHeartbeats 1000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : ι → ℝ} {k : ι → ι → ℝ}
    {z : ι → ℂ} {r ω p : ℝ} {G : Geometry κ} {j l : Arm κ} {lo x hi : ℝ}

theorem normalized_mass (hl : ∀ i, p ≤ μ i) (hQ : allMass (xy z) = 1) :
    p ≤ V μ z ∧ (p = V μ z → ∀ i, z i ≠ 0 → μ i = p) := by
  have hle (i : ι) (_ : i ∈ univ) : p * norm2 (xy z i) ≤ μ i * norm2 (xy z i) :=
    mul_le_mul_of_nonneg_right (hl i) (norm2_nn _)
  have he : (∑ i, p * norm2 (xy z i)) = p := by
    rw [← mul_sum, ← allMass,hQ,mul_one]
  refine ⟨he.symm.trans_le (sum_le_sum hle),fun heq i hi => ?_⟩
  have nonzero : norm2 (xy z i) ≠ 0 := by
    intro h
    apply hi
    simp only [norm2,xy] at h
    apply Complex.ext
    · simp only [Complex.zero_re]
      nlinarith [sq_nonneg (z i).im]
    · simp only [Complex.zero_im]
      nlinarith [sq_nonneg (z i).re]
  exact (mul_right_cancel₀ nonzero
    ((sum_eq_sum_iff_of_le hle).mp (he.trans heq) i (mem_univ _))).symm

private theorem compare_mode {w d v s : ℝ} (hw : w = ω*v) (hd : d = r*v) (hv : 0 < v)
    (hs : 0 < s) (hr : 0 < r) (hω : ω ≠ 0) (hvp : p ≤ v) :
    p*ω^2/(r*s) ≤ w^2/(d*s) ∧ (p*ω^2/(r*s) = w^2/(d*s) → p = v) := by
  have h : w^2/(d*s) = v*ω^2/(r*s) := by
    rw [hw,hd]
    apply (div_eq_div_iff (mul_pos (mul_pos hr hv) hs).ne' (mul_pos hr hs).ne').mpr
    ring
  rw [h]
  refine ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvp (sq_nonneg _))
    (mul_pos hr hs).le,fun e => ?_⟩
  exact mul_right_cancel₀ (sq_pos_of_ne_zero hω).ne'
    ((div_left_inj' (mul_pos hr hs).ne').mp e)

/-- The decomposition and the geometric/analytic window hypotheses remain
explicit. The rate matrix enters via the existing spectral theorem.
The supplied F-positivity concerns only the selected, feasible branch. -/
theorem window_mode (hk : ∀ i j, 0 ≤ k i j)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i) (hb : balanced (flow μ k))
    (hz : z ≠ 0) (hm : mode k z r ω) (hω : ω ≠ 0)
    (hQ : allMass (xy z) = 1)
    (P : Decomposition G (W (flow μ k) (xy z)) (D (flow μ k) (xy z)) (sigma (flow μ k)))
    (H : Window G j l lo x hi) (ht : r/|ω| ∈ Set.Ioo lo hi)
    (hF : ∀ a, Chosen j l a x (r/|ω|) → 0 < a.F (r/|ω|)) :
    0 < r ∧ 0 < sigma (flow μ k) ∧ ∃ a b,
      Chosen j l a x (r/|ω|) ∧ Supports G a (r/|ω|) b ∧
      p*ω^2/(r*sigma (flow μ k)) ≤ 1/((r/|ω|) * a.F (r/|ω|)) ∧
      (p*ω^2/(r*sigma (flow μ k)) = 1/((r/|ω|) * a.F (r/|ω|)) →
        p = V μ z ∧ (∀ i, z i ≠ 0 → μ i = p) ∧ Saturated P a (r/|ω|) b) := by
  obtain ⟨hw,hd⟩ := spectral hb hm
  obtain ⟨hpv,hv⟩ := normalized_mass hl hQ
  have hvp := hp.trans_le hpv
  have hr := (pseudo_mode hk hp hl hb hz hm hω).1
  have hn : W (flow μ k) (xy z) ≠ 0 := hw.symm ▸ mul_ne_zero hω hvp.ne'
  have he : (r/|ω|) * |W (flow μ k) (xy z)| = D (flow μ k) (xy z) := by
    rw [hw,hd,abs_mul,abs_of_pos hvp,← mul_assoc,div_mul_cancel₀ _ (abs_pos.mpr hω).ne']
  obtain ⟨a,b,ha,hs,hσ,hread,hsat⟩ :=
    window_readout P H hn he (div_pos hr (abs_pos.mpr hω)) ht hF
  obtain ⟨hcmp,heq⟩ := compare_mode hw hd hvp hσ hr hω hpv
  refine ⟨hr,hσ,a,b,ha,hs,hcmp.trans hread,fun e => ?_⟩
  have hmass := heq (le_antisymm hcmp (hread.trans_eq e.symm))
  exact ⟨hmass,hv hmass,hsat (le_antisymm hread (e.symm.trans_le hcmp))⟩

#print axioms normalized_mass
#print axioms window_mode
end RingTransfer
