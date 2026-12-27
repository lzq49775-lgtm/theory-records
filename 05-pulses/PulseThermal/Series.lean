import PulseThermal.Design
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Transfer of the affine design guarantee to sums of arbitrarily many
nonnegative modes, for example a collocated heat-conduction series. -/

noncomputable section
namespace PulseThermal.Sampling

theorem series {ι : Type*} (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ∈ UnitSeg)
    {R X Y H : ℝ} (hr : HasSum w R)
    (hX : HasSum (fun i => w i * (1-x i ^ p)) X)
    (hY : HasSum (fun i => w i * (1-x i)) Y)
    (hH : HasSum (fun i => w i * kernel (1/2) (x i)) H) :
    |H - estimate R X Y| ≤ E*R := by
  have hs := hH.sub (((hr.mul_left 0.502710344).add
      (hX.mul_left 0.697587551)).sub (hY.mul_left 0.197583837))
  have ht : HasSum (fun i => w i * err (x i)) (H-estimate R X Y) := by
    refine hs.congr_fun ?_
    intro i
    unfold err residual plane A B C
    ring
  have ha := hr.mul_right (-E)
  have hb := hr.mul_right E
  have l := hasSum_le (fun i => mul_le_mul_of_nonneg_left
    (abs_le.mp (pointwise _ (hx i))).1 (hw i)) ha ht
  have u := hasSum_le (fun i => mul_le_mul_of_nonneg_left
    (abs_le.mp (pointwise _ (hx i))).2 (hw i)) ht hb
  exact abs_le.mpr ⟨by linarith only [l],by linarith only [u]⟩

end PulseThermal.Sampling
