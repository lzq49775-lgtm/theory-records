import FloorThreshold
import FloorRange

/-! Universal transition in the required fraction of the initial cold
temperature rise. The assertion above the transition is a uniform gap. -/
noncomputable section
namespace Outlet.Extreme
open Set Real

theorem full_retention_unique {ι : Type*} [Fintype ι] (P : ι → UnitHX)
    (w x : ι → ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hw : ∀ i, 0 < w i)
    (hc : ∀ i, (P i).cold (w i) = r) (hx : x ∈ permitted P w r) : x = w := by
  have hle (i : ι) : x i ≤ w i := by
    have h := (rate_cap P x (show r ∈ Ioo 0 1 from ⟨hr,hr1⟩)).mp hx.2 i
    rw [← hc i,equal_flow_cold (P i) (hw i)] at h
    exact h
  have he := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hx.1.1
  exact funext fun i => he i (Finset.mem_univ i)

theorem full_retention (ι : Type*) [Fintype ι] [Nontrivial ι] {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) : constrainedGains ι r r = {0} := by
  ext q
  have hpos : 0 < bound r :=
    mul_pos (div_pos (sub_pos.mpr hr1) hr) (upper_marginal_bounds hr hr1).1
  constructor
  · rintro ⟨P,w,x,hw,hs,hc,hf,_,_,rfl⟩
    rw [full_retention_unique P w x hr hr1 hw hc hf,common_total P w r hs hc]
    simp [hr.ne']
  intro hq
  change q = 0 at hq
  obtain ⟨P,w,x,hw,hs,hc,_⟩ := finite_approach ι r 0 hr hr1 hpos
  have h0 : w ∈ permitted P w r :=
    ⟨⟨rfl,fun i => (hw i).le⟩,fun i _ => (hc i).symm.le⟩
  refine ⟨P,w,w,hw,hs,hc,h0,hw,?_,?_⟩
  · exact fun y hy h => False.elim (h (full_retention_unique P w y hr hr1 hw hc hy))
  · rw [hq,common_total P w r hs hc,div_self hr.ne',sub_self]

theorem plateau (ι : Type*) [Fintype ι] [Nontrivial ι] {r α : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (hp : ∀ z : ℝ, 0 < z → z < 1 → z ≠ r → bound z < bound r)
    (ha : 0 < α) (ha1 : α < 1) (ht : α ≤ retained r) :
    retainedGains ι α = Ico 0 (bound r) := by
  ext q
  constructor
  · rintro ⟨z,hz,hz1,h⟩
    rw [constrained_range ι (mul_pos ha hz) (mul_lt_of_lt_one_left hz ha1) hz1] at h
    have he := h.2.trans_le (permitted_le hz hz1 ha ha1)
    by_cases e : z = r
    · exact ⟨h.1, e ▸ he⟩
    exact ⟨h.1,he.trans (hp _ hz hz1 e)⟩
  intro h
  have hm := mul_pos ha hr
  have hl := mul_lt_of_lt_one_left hr ha1
  refine ⟨r,hr,hr1,?_⟩
  rw [constrained_range ι hm hl hr1,(floor_cases hm hl hr1).1 ((le_div_iff₀ hr).mp ht)]
  exact h

theorem retention_transition (ι : Type*) [Fintype ι] [Nontrivial ι] :
    ∃ r : ℝ, 0.720432194319826732194 < r ∧ r < 0.720432194319826732195 ∧
      0.74478356750640376064 < retained r ∧ retained r < 0.74478356750640376065 ∧
      0.06990551024253262762 < bound r ∧ bound r < 0.06990551024253262763 ∧
      ∀ α : ℝ, 0 < α → α < 1 →
        (α ≤ retained r → retainedGains ι α = Ico 0 (bound r)) ∧
        (retained r < α → ∃ k : ℝ, k < bound r ∧ ∀ g ∈ retainedGains ι α, g < k) := by
  obtain ⟨b,hl,hu,hz,_⟩ := global_peak 1.274510419457473674464 1.274510419457473674465
    (by norm_num) (by norm_num) critical_positive critical_negative
  obtain ⟨a,c,d,e⟩ := critical_window hl hu
  obtain ⟨g,h⟩ := retention_band hl hu
  have hb1 : 1 < b := lt_trans (by norm_num) hl
  have hb2 : b < 2 := lt_trans hu (by norm_num)
  have hr := rise_pos_of_b (one_pos.trans hb1)
  have hr1 := sub_lt_self (1:ℝ) (exp_pos (-b))
  refine ⟨1-exp (-b),a,c,g,h,d,e,?_⟩
  intro α ha ha1
  refine ⟨plateau ι hr hr1 (peak_of_critical_r (one_pos.trans hb1) hz) ha ha1,?_⟩
  intro ht
  obtain ⟨k,hk,hb⟩ := floor_uniform_drop hb1 hb2 hz ha ha1 ht
  refine ⟨k,hk,?_⟩
  rintro q ⟨z,h0,h1,hq⟩
  rw [constrained_range ι (mul_pos ha h0) (mul_lt_of_lt_one_left h0 ha1) h1] at hq
  exact hq.2.trans_le (hb z h0 h1)

end Outlet.Extreme
