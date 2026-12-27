import FloorUpper
import FloorCore
import ExtremeSplit

/-! Construct strictly feasible comparisons from below the limiting
receiver rate. This keeps the nominal reference exactly isothermal. -/
noncomputable section
namespace Outlet.Extreme
open Real Set

theorem floor_inner {r m u y : ℝ} (hr : 0 < r) (hr1 : r < 1) (hu : 1 < u)
    (hm : m ≤ floorRise r u) (hn : 0 ≤ y) (hy : y < floorGain r u) :
    ∃ t, 1 < t ∧ t < u ∧ m < floorRise r t ∧ y < floorGain r t := by
  have hz : floorGain r 1 = 0 := by
    rw [floorGain,hotLimit,div_one,upper_logRise_exp hr1,sub_sub_cancel]
    simp
  have hc : ContinuousOn (floorGain r) (Icc 1 u) := by
    intro t ht
    have h1 := ht.1
    have h2 := (lt_of_lt_of_le one_pos h1).ne'
    have h3 := (sub_pos.mpr (hr1.trans_le h1)).ne'
    apply ContinuousAt.continuousWithinAt
    unfold floorGain hotLimit
    fun_prop (disch := first | exact h2 | exact h3 | exact hr.ne')
  obtain ⟨z,hz1,hz2⟩ := exists_between hy
  have hh : z ∈ Ioo (floorGain r 1) (floorGain r u) := by
    rw [hz]
    exact ⟨lt_of_le_of_lt hn hz1,hz2⟩
  obtain ⟨t,ht,h⟩ := intermediate_value_Ioo hu.le hc hh
  exact ⟨t,ht.1,ht.2,hm.trans_lt (floor_upper_anti hr hr1 (one_pos.trans ht.1) ht.2),
    h.symm ▸ hz1⟩

theorem floor_pair {r m t y : ℝ} (hr : 0 < r) (hr1 : r < 1) (ht : 1 < t)
    (hm : m < floorRise r t) (hy : y < floorGain r t) :
    ∃ (P : Bool → UnitHX) (w x : Bool → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, (P i).cold (w i) = r) ∧ x ∈ permitted P w m ∧
      (∀ i, 0 < x i) ∧ (1+y)*r < total P x := by
  let a := (1-r)/(t-r)
  have hs := sub_pos.mpr (hr1.trans ht)
  have ha : 0 < a := div_pos (sub_pos.mpr hr1) hs
  have hb : 0 < 1-a := by
    rw [sub_pos, show a = (1-r)/(t-r) by rfl,div_lt_one hs]
    linarith
  have hf : a*t+(1-a)*r = 1 := by
    dsimp [a]
    field_simp
    ring
  have hh : a*hotLimit r t+(1-a)*r = (1+floorGain r t)*r := by
    unfold floorGain
    dsimp [a]
    field_simp
    ring
  have hp := mul_pos ha (one_pos.trans ht)
  let δ := min ((floorGain r t-y)*r/4) ((a*t)*(floorRise r t-m))
  have he : 0 < δ := lt_min (div_pos (mul_pos (sub_pos.mpr hy) hr) (by norm_num))
    (mul_pos hp (sub_pos.mpr hm))
  obtain ⟨D,hd,hD⟩ := donor_approach r (1-a) δ hr hr1 hb he
  obtain ⟨R,hc,hR⟩ := receiver_approach r a t δ hr hr1 ha ht he
  have hR' : m < R.cold (a*t) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    have hu : δ ≤ a*t*(floorRise r t-m) := min_le_right _ _
    have eq : hotLimit r t = t*floorRise r t := rfl
    rw [eq,UnitHX.Q] at hR
    linarith only [hu,hR]
  have hD' : m < D.cold ((1-a)*r) := by
    have hd' := D.cold_anti (mul_pos hb hr) (mul_lt_of_lt_one_right hb hr1)
    rw [hd] at hd'
    exact (hm.trans (floor_upper_bounds hr hr1 ht).2).trans hd'
  let P := fun i : Bool => if i then R else D
  let w := fun i : Bool => if i then a else 1-a
  let x := fun i : Bool => if i then a*t else (1-a)*r
  have hw : ∀ i, 0 < w i := by intro i; cases i; exact hb; exact ha
  have hx : ∀ i, 0 < x i := by intro i; cases i; exact mul_pos hb hr; exact hp
  have hs' : ∑ i, w i = 1 := by
    rw [Fintype.sum_bool]
    change a+(1-a) = 1
    ring
  refine ⟨P,w,x,hw,hs',?_,⟨⟨?_,fun i => (hx i).le⟩,?_⟩,hx,?_⟩
  · intro i
    cases i
    · exact hd
    · exact hc
  · rw [hs',Fintype.sum_bool]
    exact hf
  · intro i _
    cases i
    · exact hD'.le
    · exact hR'.le
  · rw [total,Fintype.sum_bool]
    have hdlt : δ ≤ (floorGain r t-y)*r/4 := min_le_left _ _
    change (1+y)*r < R.Q (a*t)+D.Q ((1-a)*r)
    linarith only [hdlt,hR,hD,hh,he]


theorem floor_approach (ι : Type*) [Fintype ι] [Nontrivial ι]
    {r m u y : ℝ} (hr : 0 < r) (hr1 : r < 1) (hu : 1 < u)
    (hm : m ≤ floorRise r u) (hn : 0 ≤ y) (hy : y < floorGain r u) :
    ∃ (P : ι → UnitHX) (w x : ι → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, (P i).cold (w i) = r) ∧ x ∈ permitted P w m ∧
      (∀ i, 0 < x i) ∧ (1+y)*r < total P x := by
  obtain ⟨t,ht,_,h,tg⟩ := floor_inner hr hr1 hu hm hn hy
  obtain ⟨P,w,x,hw,hs,hc,hf,hx,hxg⟩ := floor_pair hr hr1 ht h tg
  obtain ⟨f,a,ha,hsum⟩ := split_weights ι
  let D := fun i => replicateUnit (P (f i)) (a i) (ha i)
  let lift := fun (z : Bool → ℝ) (i : ι) => a i * z (f i)
  have hp (i : ι) : 0 < lift x i := mul_pos (ha i) (hx _)
  have hcopy (z : Bool → ℝ) (i : ι) : (D i).cold (lift z i) = (P (f i)).cold (z (f i)) :=
    copy_cold _ _ _ _
  refine ⟨D,lift w,lift x,fun i => mul_pos (ha i) (hw _),(hsum w).trans hs,?_,
    ⟨⟨(hsum x).trans (hf.1.1.trans (hsum w).symm),fun i => (hp i).le⟩,?_⟩,hp,?_⟩
  · exact fun i => (hcopy w i).trans (hc (f i))
  · intro i _
    rw [hcopy]
    exact hf.2 (f i) (hx _)
  · have hd : total D (lift x) = total P x := by
      simp only [D,lift,total,copy_duty]
      exact hsum (fun j => (P j).Q (x j))
    exact hxg.trans_eq hd.symm

end Outlet.Extreme
