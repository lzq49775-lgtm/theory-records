import ExtremeSplit
import ExtremeOptimum
import ExtremePath

/-! The actual gains at the unique optimum of finite, fixed pieces of
equipment fill a half-open interval. Both initial and optimal flows are
strictly positive. Competitors used in UniqueBest can close a branch. -/
noncomputable section
namespace Outlet.Extreme
open Finset Set

def optimalSet (ι : Type*) [Fintype ι] (r : ℝ) : Set ℝ :=
  {q | ∃ (P : ι → UnitHX) (w x : ι → ℝ), (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, (P i).cold (w i) = r) ∧ feasible w x ∧ (∀ i, 0 < x i) ∧
    UniqueBest P x ∧ q = total P x / total P w - 1}

theorem best_value {ι : Type*} [Fintype ι] {P : ι → UnitHX} {x y : ι → ℝ}
    (hb : UniqueBest P x) (hy : feasible x y) : total P y ≤ total P x := by
  by_cases h : y = x
  · rw [h]
  · exact (hb y hy h).le

theorem optimal_set_upper (ι : Type*) [Fintype ι] [Nonempty ι] (r : ℝ)
    (hr : 0 < r) (hr1 : r < 1) : optimalSet ι r ⊆ Ico 0 (bound r) := by
  rintro _ ⟨P,w,x,hw,hs,hc,hf,_,hb,rfl⟩
  refine ⟨?_,strict_upper P w x r hr hr1 hw hc hf⟩
  have hQ := common_total P w r hs hc
  have hy : feasible x w := ⟨hf.1.symm,fun i => (hw i).le⟩
  have hmax := best_value hb hy
  rw [sub_nonneg, le_div_iff₀ (hQ.symm ▸ hr : 0 < total P w), one_mul]
  exact hmax

theorem optimal_range (ι : Type*) [Fintype ι] [Nontrivial ι]
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    optimalSet ι r = Ico 0 (bound r) := by
  refine Set.Subset.antisymm (optimal_set_upper ι r hr hr1) ?_
  rintro q ⟨hq,hq'⟩
  obtain ⟨P,w,x,hw,hs,hc,hf,_,h⟩ := finite_approach ι r q hr hr1 hq'
  rw [common_total P w r hs hc, lt_sub_iff_add_lt, lt_div_iff₀ hr] at h
  have hv : r ≤ (q+1)*r := by linarith only [mul_nonneg hq hr.le]
  obtain ⟨R,hcR,hupper,y,hy,hlower⟩ := path_value_finite P w r ((q+1)*r)
    hr hr1 hw hs hc hv ⟨x,hf,h.le⟩
  obtain ⟨z,hz,hpos,hbest⟩ := positive_optimum R
  have hfz : feasible w z := ⟨hz.trans hs.symm,fun i => (hpos i).le⟩
  have hfy : feasible z y := ⟨hy.1.trans hfz.1.symm,hy.2⟩
  have heq := le_antisymm (hupper z hfz) (hlower.trans (best_value hbest hfy))
  refine ⟨R,w,z,hw,hs,hcR,hfz,hpos,hbest,?_⟩
  rw [common_total R w r hs hcR, heq, mul_div_cancel_right₀ _ hr.ne', add_sub_cancel_right]

end Outlet.Extreme
