import OutletOrder
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The optimization theorem for a finite set of independent branches.
Candidates are positive. Competitors may close arbitrary branches.
The variation argument follows the fixed-total perturbation in GainOptimum. -/
noncomputable section
namespace Outlet
open Filter Finset
open scoped Topology

variable {ι : Type*} [Fintype ι] {P : ι → UnitHX} {w : ι → ℝ}

def total (P : ι → UnitHX) (x : ι → ℝ) := ∑ i, (P i).Q (x i)
def feasible (w x : ι → ℝ) := (∑ i, x i) = ∑ i, w i ∧ ∀ i, 0 ≤ x i
def Best (P : ι → UnitHX) (w : ι → ℝ) :=
  ∀ x, feasible w x → total P x ≤ total P w
def UniqueBest (P : ι → UnitHX) (w : ι → ℝ) :=
  ∀ x, feasible w x → x ≠ w → total P x < total P w

theorem variation (hw : ∀ i, 0 < w i) (h : Best P w)
    (d : ι → ℝ) (hd : ∑ i, d i = 0) : ∑ i, (P i).g (w i) * d i = 0 := by
  let u := fun (t : ℝ) i => w i + t * d i
  have hu : ∀ i, HasDerivAt (fun t => u t i) (d i) 0 := by
    intro i
    simpa [u] using (((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (w i))
  have h0 : u 0 = w := by ext; simp [u]
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < u t i := by
    apply eventually_all.mpr
    intro i
    exact (hu i).continuousAt.eventually (lt_mem_nhds (show 0 < u 0 i by rw [h0]; exact hw i))
  have hm : IsLocalMax (fun t => total P (u t)) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), total P (u t) ≤ total P (u 0)
    rw [h0]
    filter_upwards [he] with t ht
    apply h
    refine ⟨?_,fun i => (ht i).le⟩
    dsimp [u]
    rw [sum_add_distrib, ← mul_sum, hd, mul_zero, add_zero]
  apply hm.hasDerivAt_eq_zero
  apply HasDerivAt.sum (A := fun i t => (P i).Q (u t i))
  intro i _
  have hv : HasDerivAt (P i).Q ((P i).g (w i)) (u 0 i) := by
    rw [h0]
    exact (P i).Q_diff (hw i)
  exact hv.comp 0 (hu i)

theorem stationary (hw : ∀ i, 0 < w i) (h : Best P w) :
    ∀ i j, (P i).g (w i) = (P j).g (w j) := by
  classical
  intro i j
  let d := fun l => (if l = i then (1:ℝ) else 0) - (if l = j then 1 else 0)
  have hd : ∑ l, d l = 0 := by simp [d, sum_sub_distrib]
  simpa [d, mul_sub, sum_sub_distrib, sub_eq_zero] using variation hw h d hd

theorem unique_best (hw : ∀ i, 0 < w i)
    (hg : ∀ i j, (P i).g (w i) = (P j).g (w j)) : UniqueBest P w := by
  intro y hy hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  let m := (P j).g (w j)
  have ht : (∑ i, ((P i).Q (y i) - (P i).Q (w i))) < ∑ i, m * (y i-w i) := by
    apply sum_lt_sum
    · intro i _
      dsimp [m]
      rw [← hg i j]
      by_cases hi : y i = w i
      · simp [hi]
      · exact ((P i).tangent (hw i) (hy.2 i) hi).le
    · exact ⟨j,mem_univ _, (P j).tangent (hw j) (hy.2 j) hj⟩
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hy.1, sub_self, mul_zero] at ht
  exact sub_neg.mp ht

theorem best_iff (hw : ∀ i, 0 < w i) :
    Best P w ↔ ∀ i j, (P i).g (w i) = (P j).g (w j) := by
  refine ⟨stationary hw, ?_⟩
  intro hg y hy
  by_cases he : y = w
  · rw [he]
  · exact (unique_best hw hg y hy he).le

theorem best_iff_hot (hw : ∀ i, 0 < w i)
    (hc : ∀ i j, (P i).cold (w i) = (P j).cold (w j)) :
    Best P w ↔ ∀ i j, (P i).hot (w i) = (P j).hot (w j) := by
  rw [best_iff hw]
  exact forall_congr' fun i => forall_congr' fun j => UnitHX.g_eq_iff_hot (hw i) (hw j) (hc i j)

theorem best_iff_ratio (hw : ∀ i, 0 < w i)
    (hc : ∀ i j, (P i).cold (w i) = (P j).cold (w j)) :
    Best P w ↔ ∀ i j, (P i).k / (P i).v = (P j).k / (P j).v := by
  rw [best_iff hw]
  exact forall_congr' fun i => forall_congr' fun j => UnitHX.g_eq_iff_b (hw i) (hw j) (hc i j)

end Outlet
