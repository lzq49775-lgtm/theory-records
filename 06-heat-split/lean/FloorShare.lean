import FloorTight
import FloorProtect

/-! A sharp universal fractional guarantee for attainable improvements. -/
noncomputable section
namespace Outlet.Extreme
open Real Set


open Adjust Filter
open scoped Topology

def shareCoef (r : ℝ) : ℝ := I (-logRise r) / E (-logRise r)

theorem share_coef_pos (r : ℝ) : 0 < shareCoef r :=
  div_pos (integralM_pos _ _) (E_pos _)

theorem share_coef_zero : shareCoef 0 = 1/2 := by
  simp [shareCoef, logRise, E, I_zero]

theorem share_coef_cts : ContinuousAt shareCoef 0 := by
  have hf : ContinuousAt (fun r : ℝ => -logRise r) 0 := by
    unfold logRise
    fun_prop (disch := norm_num)
  have hi : ContinuousAt I (-logRise 0) := (integralM_deriv 0 _).continuousAt
  have hi' := hi.comp (f := fun r : ℝ => -logRise r) hf
  have he := (E_diff _).continuousAt.comp (f := fun r : ℝ => -logRise r) hf
  exact hi'.div he (E_pos _).ne'

theorem share_coef_value {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    shareCoef r = (logRise r - r) / (logRise r * r) := by
  have hb := limit_log_pos hr hr1
  have he : logRise r * E (-logRise r) = r := by
    have hd := E_equation (-logRise r)
    rw [upper_logRise_exp hr1] at hd
    linarith only [hd]
  have hq := E_I (-logRise r)
  rw [shareCoef,div_eq_div_iff (E_pos _).ne' (mul_pos hb hr).ne']
  linear_combination r * hq - he

theorem share_coef_ratio {r α : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ha : 0 < α) (ha1 : α < 1) :
    portion r (α*r) = 1 - α * shareCoef (α*r) / shareCoef r := by
  have hm := mul_pos ha hr
  have hm1 := (mul_lt_of_lt_one_left hr ha1).trans hr1
  have hb := limit_log_pos hr hr1
  have hd := limit_log_pos hm hm1
  have ht : 0 < logRise r - r := sub_pos.mpr ((one_lt_div hr).mp (upper_theta_gt_one hr hr1))
  rw [share_coef_value hr hr1, share_coef_value hm hm1,portion]
  field_simp
  ring

theorem share_small {α c : ℝ} (ha : 0 < α) (ha1 : α < 1) (hc : 1-α < c) :
    ∃ r ∈ Ioo (0:ℝ) 1, portion r (α*r) < c := by
  have h₁ : ContinuousAt (fun r => shareCoef (α*r)) 0 :=
    ContinuousAt.comp (f := (α * ·)) (g := shareCoef)
      (by simpa only [mul_zero] using share_coef_cts) (by fun_prop)
  have h₂ : ContinuousAt (fun r : ℝ => 1 - α * shareCoef (α*r) / shareCoef r) 0 :=
    continuousAt_const.sub ((continuousAt_const.mul h₁).div share_coef_cts (share_coef_pos _).ne')
  have h₃ : 1 - α * shareCoef (α*0) / shareCoef 0 < c := by
    rw [mul_zero, mul_div_cancel_right₀ _ (share_coef_pos _).ne']
    exact hc
  have h₄ := h₂.eventually (gt_mem_nhds h₃)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h₄
  let r := min (δ/2) (1/2)
  have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have hdr : dist r 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hr]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  exact ⟨r,⟨hr,hr1⟩,by rw [share_coef_ratio hr hr1 ha ha1]; exact hd hdr⟩


/-- Ratios for actual restricted and unrestricted optima, with a
strictly positive unrestricted increment. -/
def shareSet (ι : Type*) [Fintype ι] (α : ℝ) : Set ℝ :=
  {q | ∃ (r : ℝ) (P : ι → UnitHX) (w x y : ι → ℝ), r ∈ Ioo 0 1 ∧
    (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, (P i).cold (w i) = r) ∧
    feasible w x ∧ (∀ i, 0 < x i) ∧ UniqueBest P x ∧ total P w < total P x ∧
    y ∈ permitted P w (α*r) ∧ (∀ i, 0 < y i) ∧
    (∀ z ∈ permitted P w (α*r), z ≠ y → total P z < total P y) ∧
    q = (total P y-total P w)/(total P x-total P w)}

theorem share_bound {ι : Type*} [Fintype ι] {α q : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hq : q ∈ shareSet ι α) : 1-α < q ∧ q ≤ 1 := by
  obtain ⟨r,P,w,x,y,_,hw,_,hwr,hx,_,hb,hg,hy,_,hmax,rfl⟩ := hq
  have hne : x ≠ w := by rintro rfl; exact (lt_irrefl _ hg)
  obtain ⟨z,hz,hp,hc,h⟩ := protect_gain P w x α hw hx hne ha ha1
  have hperm : z ∈ permitted P w (α*r) := ⟨hz,fun i _ => by simpa only [hwr i] using hc i⟩
  have hzy : total P z ≤ total P y := by
    by_cases he : z = y
    · rw [he]
    · exact (hmax z hperm he).le
  have hyx := best_value hb (y := y) ⟨hy.1.1.trans hx.1.symm,hy.1.2⟩
  rw [lt_div_iff₀ (sub_pos.mpr hg),div_le_one (sub_pos.mpr hg)]
  exact ⟨by linarith only [h,hzy],by linarith only [hyx]⟩


theorem share_approach {α c : ℝ} (ha : 0 < α) (ha1 : α < 1) (h : 1-α < c) :
    ∃ q ∈ shareSet Bool α, q < c := by
  obtain ⟨r,hr,hc⟩ := share_small ha ha1 h
  have hp := (sub_pos.mpr ha1).trans h
  have hm := mul_pos ha hr.1
  have hl := mul_lt_of_lt_one_left hr.1 ha1
  obtain ⟨P,w,t,hw,hs,hwr,ht,_,hg,hcmp⟩ := share_example hm hl hr.2 hp hc
  obtain ⟨x,hx,hxp,hb⟩ := positive_optimum P
  have htx := best_value hb (y := t) ⟨ht.1.trans (hs.trans hx.symm),ht.2⟩
  have hx' : feasible w x := ⟨hx.trans hs.symm,fun i => (hxp i).le⟩
  have hpositive := hg.trans_le htx
  have hw' : w ∈ permitted P w (α*r) :=
    ⟨⟨rfl,fun i => (hw i).le⟩,fun i _ => by rw [hwr i]; exact hl.le⟩
  obtain ⟨y,hy,hyp,hmy⟩ := floor_optimum P w
    (show α*r ∈ Ioo 0 1 from ⟨hm,hl.trans hr.2⟩) hs ⟨w,hw'⟩
  refine ⟨_,⟨r,P,w,x,y,hr,hw,hs,hwr,hx',hxp,hb,hpositive,hy,hyp,hmy,rfl⟩,?_⟩
  rw [div_lt_iff₀ (sub_pos.mpr hpositive)]
  exact (hcmp y hy).trans_le (mul_le_mul_of_nonneg_left (by linarith only [htx]) hp.le)

theorem share_sharp {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    IsGLB (shareSet Bool α) (1-α) ∧ 1-α ∉ shareSet Bool α := by
  refine ⟨⟨fun _ h => (share_bound ha ha1 h).1.le,?_⟩,fun h =>
    (lt_irrefl _ (share_bound ha ha1 h).1)⟩
  intro c hc
  by_contra! h
  obtain ⟨q,hq,hl⟩ := share_approach ha ha1 h
  exact (not_le_of_gt hl) (hc hq)

end Outlet.Extreme
