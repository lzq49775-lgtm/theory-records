import ExtremeBase

/-! Equal cold outlets at arbitrary positive total flow.
All inverses are restricted to the physical open intervals. -/
noncomputable section
namespace Outlet.Extreme
open Adjust Set
open scoped Topology

theorem equal_cold_anti (p : UnitHX) : StrictAntiOn p.cold (Ioi 0) :=
  fun _ hx _ _ h => p.cold_anti hx h

/-- In the positive coordinate a = K/x, the odds equal a E(a-b).
The auxiliary endpoint a = 0 never represents a finite trial flow. -/
theorem equal_cold_bij (p : UnitHX) : BijOn p.cold (Ioi 0) (Ioo 0 1) := by
  refine ⟨fun _ hx => p.cold_bounds hx, (equal_cold_anti p).injOn, ?_⟩
  intro r hr
  let t := r/(1-r)
  have hd := sub_pos.mpr hr.2
  have ht : 0 < t := div_pos hr.1 hd
  let F := fun a : ℝ => a * E (a-p.b)
  have hE : Continuous E := continuous_iff_continuousAt.mpr fun a => (E_diff a).continuousAt
  have hf : Continuous F :=
    continuous_id.mul (hE.comp (continuous_id.sub continuous_const))
  let A := t/E (-p.b)
  have hA : 0 < A := div_pos ht (E_pos _)
  have hl : F 0 < t := by simpa only [F, zero_mul] using ht
  have hu : t ≤ F A := by
    have he : E (-p.b) < E (A-p.b) := E_strict (by linarith only [hA])
    exact (div_mul_cancel₀ t (E_pos (-p.b)).ne').symm.le.trans
      (mul_le_mul_of_nonneg_left he.le hA.le)
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hA.le hf.continuousOn
    (show t ∈ Icc (F 0) (F A) from ⟨hl.le, hu⟩)
  have hp : 0 < a := lt_of_le_of_ne ha.1 (fun h => hl.ne (h.symm ▸ he))
  refine ⟨p.k/a, div_pos p.hk hp, ?_⟩
  have ha' : p.a (p.k/a) = a := by
    rw [UnitHX.a, ← div_eq_mul_inv, div_div_cancel₀ p.hk.ne']
  have ho : p.odds (p.k/a) = t := by
    rw [UnitHX.odds, UnitHX.z, ha']
    exact he
  rw [UnitHX.cold, div_eq_iff (add_pos one_pos (p.odds_pos (div_pos p.hk hp))).ne', ho]
  unfold t
  field_simp

/-- Positive cold-side flow giving the requested outlet, for 0 < r < 1. -/
def equalFlow (p : UnitHX) := Function.invFunOn p.cold (Ioi 0)

theorem equal_flow_spec (p : UnitHX) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    0 < equalFlow p r ∧ p.cold (equalFlow p r) = r :=
  Function.invFunOn_pos ((equal_cold_bij p).surjOn hr)

theorem equal_flow_cold (p : UnitHX) {x : ℝ} (hx : 0 < x) :
    equalFlow p (p.cold x) = x :=
  (equal_cold_bij p).injOn.leftInvOn_invFunOn hx

theorem equal_flow_anti (p : UnitHX) : StrictAntiOn (equalFlow p) (Ioo 0 1) := by
  intro r hr s hs hrs
  obtain ⟨h₁,h₂⟩ := equal_flow_spec p hr
  obtain ⟨h₃,h₄⟩ := equal_flow_spec p hs
  exact ((equal_cold_anti p).lt_iff_lt h₁ h₃).mp (by rw [h₂,h₄]; exact hrs)

theorem equal_flow_continuous (p : UnitHX) : ContinuousOn (equalFlow p) (Ioo 0 1) := by
  intro r hr
  have him : equalFlow p '' Ioo 0 1 ∈ 𝓝 (equalFlow p r) := by
    apply Filter.mem_of_superset (Ioi_mem_nhds (equal_flow_spec p hr).1)
    exact fun x hx => ⟨p.cold x, p.cold_bounds hx, equal_flow_cold p hx⟩
  have h : ContinuousAt (equalFlow p) r :=
    (equal_flow_anti p).dual_right.continuousAt_of_image_mem_nhds
      (Ioo_mem_nhds hr.1 hr.2) him
  exact h.continuousWithinAt

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem equal_demand_anti (P : ι → UnitHX) :
    StrictAntiOn (fun r => ∑ i, equalFlow (P i) r) (Ioo 0 1) := by
  intro r hr s hs h
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact Finset.sum_lt_sum (fun i _ => (equal_flow_anti (P i) hr hs h).le)
    ⟨j, Finset.mem_univ _, equal_flow_anti (P j) hr hs h⟩

/-- The outlet temperatures under an even split bracket the unique
temperature solving the scalar balance equation. -/
theorem equal_level (P : ι → UnitHX) (W : ℝ) (hW : 0 < W) :
    ∃! r : ℝ, r ∈ Ioo 0 1 ∧ (∑ i, equalFlow (P i) r) = W := by
  let d := W / (Fintype.card ι : ℝ)
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < d := div_pos hW hn
  have hsum : (∑ _i : ι, d) = W := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn.ne'
  let C := fun i => (P i).cold d
  let S := fun r => ∑ i, equalFlow (P i) r
  have hc (i : ι) : C i ∈ Ioo 0 1 := (P i).cold_bounds hd
  have ht : ContinuousOn S (Ioo 0 1) :=
    continuousOn_finset_sum _ fun i _ => equal_flow_continuous (P i)
  obtain ⟨i,_,hl⟩ := Finset.exists_min_image Finset.univ C Finset.univ_nonempty
  obtain ⟨j,_,hu⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  have blo : S (C j) ≤ W := by
    refine le_trans ?_ hsum.le
    exact Finset.sum_le_sum fun a ha =>
      ((equal_flow_anti (P a)).antitoneOn (hc a) (hc j) (hu a ha)).trans_eq
        (equal_flow_cold (P a) hd)
  have bhi : W ≤ S (C i) := by
    refine le_trans hsum.symm.le ?_
    exact Finset.sum_le_sum fun a ha =>
      (equal_flow_cold (P a) hd).symm.le.trans
        ((equal_flow_anti (P a)).antitoneOn (hc i) (hc a) (hl a ha))
  obtain ⟨r,hr,he⟩ := ht.surjOn_Icc (hc j) (hc i)
    (show W ∈ Icc (S (C j)) (S (C i)) from ⟨blo,bhi⟩)
  exact ⟨r,⟨hr,he⟩,fun _ hs => (equal_demand_anti P).injOn hs.1 hr (hs.2.trans he.symm)⟩

/-- Existence and uniqueness for the original fixed equipment at any W > 0. -/
theorem equal_assignment {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → UnitHX) (W : ℝ) (hW : 0 < W) :
    ∃! w : ι → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i) = W ∧
      ∀ i j, (P i).cold (w i) = (P j).cold (w j) := by
  obtain ⟨r,⟨hr,hs⟩,huniq⟩ := equal_level P W hW
  have hf (i : ι) := equal_flow_spec (P i) hr
  refine ⟨fun i => equalFlow (P i) r, ⟨fun i => (hf i).1, hs,
    fun i j => (hf i).2.trans (hf j).2.symm⟩, ?_⟩
  rintro w ⟨hw,hws,hc⟩
  obtain ⟨j⟩ := ‹Nonempty ι›
  have he (i : ι) : equalFlow (P i) ((P j).cold (w j)) = w i := by
    rw [← hc i j, equal_flow_cold (P i) (hw i)]
  have hj := huniq ((P j).cold (w j)) ⟨(P j).cold_bounds (hw j),
    (Finset.sum_congr rfl (fun i _ => he i)).trans hws⟩
  exact funext fun i => (he i).symm.trans (congrArg (equalFlow (P i)) hj)

/-- Minimum over flowing branches. Since every physical cold outlet is
less than 1, a closed branch can be omitted by assigning it the value 1. -/
def minimumCold (P : ι → UnitHX) (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun i => if 0 < x i then (P i).cold (x i) else 1)

theorem equal_minimum_attained (P : ι → UnitHX) (x : ι → ℝ)
    (hs : 0 < ∑ i, x i) :
    ∃ i, 0 < x i ∧ minimumCold P x = (P i).cold (x i) := by
  have h : ∃ j, 0 < x j := by
    by_contra! h
    exact not_le_of_gt hs (Finset.sum_nonpos fun i _ => h i)
  obtain ⟨j,hj⟩ := h
  let f := fun i => if 0 < x i then (P i).cold (x i) else 1
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  have hl : f i < 1 := by
    rw [← he]
    exact (Finset.inf'_le f (Finset.mem_univ j)).trans_lt
      (by simpa only [f,if_pos hj] using ((P j).cold_bounds hj).2)
  have hi : 0 < x i := by
    apply of_not_not
    intro hn
    exact hl.ne (if_neg hn)
  exact ⟨i,hi,he.trans (if_pos hi)⟩

/-- The outlet floor r imposes an independent upper flow limit on each unit. -/
theorem equal_floor_iff (P : ι → UnitHX) (x : ι → ℝ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    r ≤ minimumCold P x ↔ ∀ i, x i ≤ equalFlow (P i) r := by
  let f := fun i => if 0 < x i then (P i).cold (x i) else 1
  constructor
  · intro h i
    obtain ⟨hp,he⟩ := equal_flow_spec (P i) hr
    by_contra! hi
    have hle : r ≤ f i := h.trans (Finset.inf'_le f (Finset.mem_univ i))
    rw [show f i = (P i).cold (x i) from if_pos (hp.trans hi)] at hle
    exact not_le_of_gt ((P i).cold_anti hp hi) (he.le.trans hle)
  · intro h
    apply Finset.le_inf'
    intro i _
    split
    · next hi =>
        obtain ⟨hp,he⟩ := equal_flow_spec (P i) hr
        exact he.ge.trans ((equal_cold_anti (P i)).antitoneOn hi hp (h i))
    · exact hr.2.le

/-- An exact feasibility test for a prescribed minimum outlet and total flow. -/
theorem equal_floor_feasible (P : ι → UnitHX) (W : ℝ) (hW : 0 < W)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    (∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = W ∧ r ≤ minimumCold P x) ↔
    W ≤ ∑ i, equalFlow (P i) r := by
  constructor
  · rintro ⟨x,_,hs,h⟩
    exact hs.ge.trans (Finset.sum_le_sum fun i _ => (equal_floor_iff P x hr).mp h i)
  · intro hw
    obtain ⟨s,⟨hs,he⟩,_⟩ := equal_level P W hW
    have hrs : r ≤ s := by
      by_contra! h
      exact not_le_of_gt (equal_demand_anti P hs hr h) (he.le.trans hw)
    refine ⟨fun i => equalFlow (P i) s, fun i => (equal_flow_spec (P i) hs).1.le,
      he, (equal_floor_iff P _ hr).mpr ?_⟩
    exact fun i => (equal_flow_anti (P i)).antitoneOn hr hs hrs

/-- Equal outlets uniquely maximize the minimum active cold outlet.
Competitors may close arbitrary branches. -/
theorem equal_maximin (P : ι → UnitHX) {w x : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hc : ∀ i j, (P i).cold (w i) = (P j).cold (w j))
    (hx : feasible w x) (hne : x ≠ w) : minimumCold P x < minimumCold P w := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hmin : minimumCold P w = (P j).cold (w j) := by
    apply Finset.inf'_eq_of_forall
    intro i _
    rw [if_pos (hw i),hc i j]
  rw [hmin]
  by_contra! h
  have hl := (equal_floor_iff P x ((P j).cold_bounds (hw j))).mp h
  have hle (i : ι) : x i ≤ w i := by
    have hi := hl i
    rw [← hc i j, equal_flow_cold (P i) (hw i)] at hi
    exact hi
  have he := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hx.1
  exact hne (funext fun i => he i (Finset.mem_univ i))

/-- There is one allocation serving both objectives exactly when the
equipment ratios agree. This condition is independent of total flow. -/
theorem equal_joint_iff (P : ι → UnitHX) (W : ℝ) (hW : 0 < W) :
    (∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = W ∧ Best P x ∧
      ∀ y, feasible x y → minimumCold P y ≤ minimumCold P x) ↔
    ∀ i j, (P i).k / (P i).v = (P j).k / (P j).v := by
  obtain ⟨w,⟨hw,hs,hc⟩,_⟩ := equal_assignment P W hW
  rw [← best_iff_ratio hw hc]
  constructor
  · rintro ⟨x,hx,ht,hb,hm⟩
    have he : x = w := by
      by_contra h
      have hl := equal_maximin P hw hc (x := x) ⟨ht.trans hs.symm,hx⟩ h
      exact not_le_of_gt hl (hm w ⟨hs.trans ht.symm,fun i => (hw i).le⟩)
    exact he ▸ hb
  · intro hb
    refine ⟨w,fun i => (hw i).le,hs,hb,?_⟩
    intro y hy
    by_cases h : y = w
    · rw [h]
    exact (equal_maximin P hw hc hy h).le

end Outlet.Extreme
