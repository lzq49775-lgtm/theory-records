import PulseThermal.Noise
import PulseThermal.Series

/-! Direct comparison against the best nonlinear equal-spacing estimator,
with the supremum restricted to finite positive time constants. -/

noncomputable section
namespace PulseThermal.Sampling
open Half

def midpoint (m n : ℝ) := (lo m n + hi m n)/2
def equalRadius := factor^2/4

theorem equal_upper (μ : Law) (hμ : μ.Physical) :
    |μ.peak (1/2) - midpoint μ.mean (μ.moment (1/2))| ≤ equalRadius := by
  have h := Law.feasible Half.unit hμ
  have he := (minimax_midpoint h h le_rfl).1 μ ⟨le_rfl,le_rfl⟩ rfl
  change |μ.peak (1/2) - midpoint μ.mean (μ.moment (1/2))| ≤ W2 μ.mean (μ.moment (1/2))/2 at he
  unfold equalRadius
  linarith only [he, minimax_width.1 _ _ h]

theorem equal_lower (f : ℝ → ℝ → ℝ) {B : ℝ}
    (hB : ∀ μ : Law, μ.Physical → |μ.peak (1/2) - f μ.mean (μ.moment (1/2))| ≤ B) :
    equalRadius ≤ B := by
  by_contra! h
  obtain ⟨m,n,hf,hw⟩ := minimax_width.2
  obtain ⟨μ,hm,hn,he⟩ := (minimax_midpoint hf hf le_rfl).2 (f m n)
  have hμ : Fits μ (1/2) m n := ⟨le_antisymm hm.2 hm.1,hn⟩
  obtain ⟨ν,hν,hnf,hv⟩ := physical_approx Half.unit hf μ hμ
    (continuous_kernel Half.unit.1) (sub_pos.mpr h)
  have ht := hB ν hν
  rw [hnf.1,hnf.2] at ht
  change W2 m n/2 ≤ _ at he
  rw [hw] at he
  change |ν.peak (1/2)-μ.peak (1/2)| < equalRadius-B at hv
  rw [abs_sub_comm] at hv
  have hs := abs_sub_le (μ.peak (1/2)) (ν.peak (1/2)) (f m n)
  unfold equalRadius at hv
  linarith only [ht,hv,he,hs]

theorem error_ratio : E ≤ 0.369*equalRadius := by
  have hr : r ≤ 1.414214 := by nlinarith [r_sq]
  unfold E equalRadius factor
  nlinarith only [hr,r_sq]

theorem improvement (f : ℝ → ℝ → ℝ) {b : ℝ}
    (hb : ∀ μ : Law, μ.Physical → |μ.peak (1/2) - f μ.mean (μ.moment (1/2))| ≤ b)
    (μ : Law) :
    |μ.peak (1/2) - (A + B*μ.mean + C*μ.moment p)| ≤ 0.369*b :=
  (uniform μ).trans (error_ratio.trans
    (mul_le_mul_of_nonneg_left (equal_lower f hb) (by norm_num)))

end PulseThermal.Sampling
