import FixedRatio
import FixedPath
import FixedSplit

/-! Exact attainable interval of fractions of the optimum increment.
Exclude zero denominators by requiring strict improvement at the optimum. -/
noncomputable section
namespace Outlet.Extreme
open Set

def fixedShares (ι : Type*) [Fintype ι] (r m : ℝ) : Set ℝ :=
  {q | ∃ (P : ι → UnitHX) (w x y : ι → ℝ), (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i, (P i).cold (w i) = r) ∧
    feasible w x ∧ (∀ i, 0 < x i) ∧ UniqueBest P x ∧ total P w < total P x ∧
    y ∈ permitted P w m ∧ (∀ i, 0 < y i) ∧
    (∀ z ∈ permitted P w m, z ≠ y → total P z < total P y) ∧
    q = (total P y-total P w)/(total P x-total P w)}

theorem fixed_share_bound {ι : Type*} [Fintype ι] {r m : ℝ}
    (hm : 0 < m) (hl : m < r) (hr1 : r < 1) :
    fixedShares ι r m ⊆ Ioc (portion r m) 1 := by
  rintro _ ⟨P,w,x,y,hw,_,hc,hx,_,hb,hg,hy,_,hy',rfl⟩
  have hne : x ≠ w := by rintro rfl; exact lt_irrefl _ hg
  obtain ⟨z,hz,_,h⟩ := fixed_guarantee P w x hm hl hr1 hw hc hx hne
  have hzy : total P z ≤ total P y := by
    by_cases he : z = y
    · rw [he]
    exact (hy' z hz he).le
  have hyx := best_value hb (y := y) ⟨hy.1.1.trans hx.1.symm,hy.1.2⟩
  refine ⟨(lt_div_iff₀ (sub_pos.mpr hg)).mpr ?_,(div_le_one (sub_pos.mpr hg)).mpr ?_⟩
  · linarith only [h,hzy]
  · linarith only [hyx]

theorem fixed_share_of_values {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → UnitHX) (w : ι → ℝ) {r m c : ℝ} (hm : 0 < m) (hl : m < r) (hr1 : r < 1)
    (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1) (hc : ∀ i, (P i).cold (w i) = r)
    (hg : r < pathMaximum w P)
    (hv : floorPathMax P w m - r = c * (pathMaximum w P - r)) :
    c ∈ fixedShares ι r m := by
  obtain ⟨x,hx,hp,hb⟩ := positive_optimum P
  have hw' : w ∈ permitted P w m :=
    ⟨⟨rfl,fun i => (hw i).le⟩,fun i _ => hl.le.trans_eq (hc i).symm⟩
  obtain ⟨y,hy,hq,hy'⟩ := floor_optimum P w (show m ∈ Ioo 0 1 from
    ⟨hm,hl.trans hr1⟩) hs ⟨w,hw'⟩
  have hx' : feasible w x := ⟨hx.trans hs.symm,fun i => (hp i).le⟩
  obtain ⟨h₁,z,hz,h₂⟩ := path_maximum_attained w P hw hs
  have he : total P x = pathMaximum w P :=
    (h₁ _ hx').antisymm (h₂.trans (best_value hb ⟨hz.1.trans hx'.1.symm,hz.2⟩))
  obtain ⟨h₃,t,ht,h₄⟩ := floor_path_attained P w hr1 hm hl.le hw hs hc
  have hf : total P y = floorPathMax P w m := by
    apply (h₃ _ hy).antisymm
    by_cases h : t = y
    · exact h ▸ h₄
    exact h₄.trans (hy' t ht h).le
  have h₀ := common_total P w r hs hc
  refine ⟨P,w,x,y,hw,hs,hc,hx',hp,hb,by rwa [he,h₀],hy,hq,hy',?_⟩
  rw [he,hf,h₀,hv,mul_div_cancel_right₀ _ (sub_pos.mpr hg).ne']


theorem fixed_range (ι : Type*) [Fintype ι] [Nontrivial ι] {r m : ℝ}
    (hm : 0 < m) (hl : m < r) (hr1 : r < 1) :
    fixedShares ι r m = Ioc (portion r m) 1 := by
  refine Set.Subset.antisymm (fixed_share_bound hm hl hr1) ?_
  rintro c ⟨hc,hc1⟩
  have hp := ((sub_pos.mpr ((div_lt_one (hm.trans hl)).mpr hl)).trans
    (fixed_fraction_bounds hm hl hr1).1).trans hc
  obtain ⟨P,w,x,hw,hs,hwr,hx,_,hg,hcmp⟩ := share_example hm hl hr1 hp hc
  have h₀ := common_total P w r hs hwr
  have h₁ := (path_maximum_attained w P hw hs).1 x hx
  obtain ⟨y,hy,h₂⟩ := (floor_path_attained P w hr1 hm hl.le hw hs hwr).2
  have h₃ : floorPathMax P w m - r ≤ c*(pathMaximum w P - r) := by
    have h := hcmp y hy
    rw [h₀] at h
    linarith only [h,h₂,mul_le_mul_of_nonneg_left h₁ hp.le]
  obtain ⟨Q,hQ,hg',he⟩ := fixed_ratio_path P w hm hl hr1 hw hs hwr
    (h₀.symm.trans_lt (hg.trans_le h₁)) h₃ hc1
  obtain ⟨R,a,ha,hs',hc',h₄,h₅⟩ := fixed_split ι Q w hm hl hr1 hw hs hQ
  exact fixed_share_of_values R a hm hl hr1 ha hs' hc'
    (hg'.trans_eq h₄.symm) (by rw [h₄,h₅,he])

theorem uniform_share_range (ι : Type*) [Fintype ι] [Nontrivial ι] {α : ℝ}
    (ha : 0 < α) (ha1 : α < 1) :
    shareSet ι α = Ioc (1-α) 1 := by
  refine Set.Subset.antisymm (fun _ h => share_bound ha ha1 h) ?_
  rintro c ⟨hc,hc1⟩
  obtain ⟨r,hr,h⟩ := share_small ha ha1 hc
  have he := fixed_range ι (mul_pos ha hr.1) (mul_lt_of_lt_one_left hr.1 ha1) hr.2
  have hc' : c ∈ fixedShares ι r (α*r) := he.symm ▸ (show c ∈ Ioc (portion r (α*r)) 1 from ⟨h,hc1⟩)
  obtain ⟨P,w,x,y,hw⟩ := hc'
  exact ⟨r,P,w,x,y,hr,hw⟩

end Outlet.Extreme
