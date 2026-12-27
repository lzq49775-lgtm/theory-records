import FloorFormula
import FloorPath

/-! Exact optimum range with a common minimum outlet on operating branches. -/
noncomputable section
namespace Outlet.Extreme
open Set

def constrainedGains (ι : Type*) [Fintype ι] (r m : ℝ) : Set ℝ :=
  { q | ∃ (P : ι → UnitHX) (w x : ι → ℝ), (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, (P i).cold (w i) = r) ∧ x ∈ permitted P w m ∧ (∀ i, 0 < x i) ∧
    (∀ y ∈ permitted P w m, y ≠ x → total P y < total P x) ∧
    q = total P x / total P w - 1 }

theorem constrained_range (ι : Type*) [Fintype ι] [Nontrivial ι] {r m : ℝ}
    (hm : 0 < m) (hl : m < r) (hr1 : r < 1) :
    constrainedGains ι r m = Ico 0 (allowedGain r m) := by
  have hr := hm.trans hl
  ext q
  constructor
  · rintro ⟨P,w,x,hw,hs,hc,hf,_,hb,rfl⟩
    refine ⟨?_,floor_gain_upper P w x hm hl hr1 hw hc hf⟩
    have h0 : w ∈ permitted P w m :=
      ⟨⟨rfl,fun i => (hw i).le⟩,fun i _ => hl.le.trans (hc i).symm.le⟩
    have hg : total P w ≤ total P x := by
      by_cases he : w = x
      · rw [he]
      · exact (hb w h0 he).le
    have hp : 0 < total P w := (common_total P w r hs hc).symm ▸ hr
    rw [sub_nonneg,le_div_iff₀ hp,one_mul]
    exact hg
  rintro ⟨hq,hq'⟩
  obtain ⟨hu,_,ha⟩ := cap_location hm hl hr1
  obtain ⟨P,w,x,hw,hs,hc,hf,_,h⟩ := floor_approach ι hr hr1 hu ha hq hq'
  have hv : r ≤ (1+q)*r := by linarith only [mul_nonneg hq hr.le]
  obtain ⟨R,hcR,hupper,y,hy,hlower⟩ := floor_path_value P w r m ((1+q)*r)
    hr hr1 hm hl hw hs hc hv ⟨x,hf,h.le⟩
  obtain ⟨z,hz,hpos,hbest⟩ :=
    floor_optimum R w ⟨hm,hl.trans hr1⟩ hs (show (permitted R w m).Nonempty from ⟨y,hy⟩)
  have hyz : total R y ≤ total R z := by
    by_cases he : y = z
    · rw [he]
    · exact (hbest y hy he).le
  have heq := le_antisymm (hupper z hz) (hlower.trans hyz)
  refine ⟨R,w,z,hw,hs,hcR,hz,hpos,hbest,?_⟩
  rw [common_total R w r hs hcR, heq, mul_div_cancel_right₀ _ hr.ne']
  ring

def retainedGains (ι : Type*) [Fintype ι] (α : ℝ) : Set ℝ :=
  {q | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ q ∈ constrainedGains ι r (α*r)}

end Outlet.Extreme
