import FloorShare
import FloorPath

/-!
Interpolation of the *ratio* of the two optimal increments, for the same
equipment at each parameter. The zero-parameter network has no free gain.
We remove it before applying the intermediate value theorem.
-/
noncomputable section
namespace Outlet.Extreme
open Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- Equal nominal outlets turn the optimality test into equality of z. -/
theorem fixed_path_best_z (P : ι → UnitHX) (w : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (hw : ∀ i, 0 < w i) (hc : ∀ i, (P i).cold (w i) = r) :
    Best P w ↔ ∀ i j, (P i).z (w i) = (P j).z (w j) := by
  rw [best_iff hw]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [UnitHX.g, UnitHX.g, hc, hc]
  constructor
  · intro h
    exact gain_strict.injective (mul_left_cancel₀ (sq_pos_of_pos hr).ne' h)
  · intro h
    rw [h]

/-- If the initial unique free optimizer is strictly feasible, every
free optimizer at nearby parameter values is strictly feasible too.
The compact variable in the closed projection is the entire simplex. -/
theorem fixed_path_slack {X : Type*} [TopologicalSpace X]
    (P : X → ι → UnitHX) (w : ι → ℝ) (m : ℝ) (u : X)
    (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1)
    (hk : ∀ i, Continuous (fun t => (P t i).k))
    (hb : ∀ i, Continuous (fun t => (P t i).b))
    (hu : UniqueBest (P u) w) (hm : ∀ i, m < (P u i).cold (w i)) :
    ∀ᶠ t in 𝓝 u, ∀ x, feasible w x → pathMaximum w (P t) ≤ total (P t) x →
      ∀ i, x i * m < (P t i).Q (x i) := by
  letI : CompactSpace {x // feasible w x} :=
    isCompact_iff_compactSpace.mp (path_feasible_compact w hs)
  let A := {z : X × {x // feasible w x} |
    ∀ i, z.2.val i * m < (P z.1 i).Q (z.2.val i)}
  have hA : IsOpen A := by
    unfold A
    rw [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    have hx : Continuous (fun z : X × {x // feasible w x} => z.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact isOpen_lt (hx.mul continuous_const)
      (path_duty_continuous (X := X × {x // feasible w x})
        (fun z => P z.1 i) (fun z => z.2.val i) ((hk i).comp continuous_fst)
        ((hb i).comp continuous_fst) hx (fun z => z.2.property.2 i))
  let G := {z : X × {x // feasible w x} | pathMaximum w (P z.1) ≤ total (P z.1) z.2.val}
  have hG : IsClosed G := isClosed_le
    ((path_maximum_continuous w P hs hk hb).comp continuous_fst) (path_total_continuous w P hk hb)
  have hclosed := isClosedMap_fst_of_compactSpace _ (hG.inter hA.isClosed_compl)
  have hmem : u ∈ (Prod.fst '' (G ∩ Aᶜ))ᶜ := by
    rintro ⟨⟨t, x⟩, ⟨hx, hn⟩, rfl⟩
    have he : x.val = w := by
      by_contra hne
      have hw' : feasible w w := ⟨rfl, fun i => (hw i).le⟩
      have hle := (path_maximum_attained w (P t) hw hs).1 w hw'
      exact not_lt_of_ge (hle.trans hx) (hu x.val x.property hne)
    apply hn
    change ∀ i, x.val i * m < (P t i).Q (x.val i)
    rw [he]
    exact fun i => mul_lt_mul_of_pos_left (hm i) (hw i)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hmem] with t ht
  intro x hx hmax
  by_contra hn
  exact ht ⟨⟨t, ⟨x, hx⟩⟩, ⟨hmax, hn⟩, rfl⟩

/-- Reaching a target ratio no smaller than the starting ratio, up to
and including one, with a strictly positive unrestricted increment. -/
theorem fixed_ratio_path {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → UnitHX) (w : ι → ℝ) {r m c : ℝ}
    (hm : 0 < m) (hl : m < r) (hr1 : r < 1)
    (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1)
    (hc : ∀ i, (P i).cold (w i) = r) (hg : r < pathMaximum w P)
    (hq : floorPathMax P w m - r ≤ c*(pathMaximum w P - r)) (hc1 : c ≤ 1) :
    ∃ R : ι → UnitHX, (∀ i, (R i).cold (w i) = r) ∧
      r < pathMaximum w R ∧ floorPathMax R w m - r = c*(pathMaximum w R - r) := by
  have hr := hm.trans hl
  choose q hq' using fun i => path_unit (P i) (hw i) hr hr1 (hc i)
  let R := fun t i => q i t
  have hRc (t : unitInterval) (i : ι) : (R t i).cold (w i) = r := (hq' i).1 t
  have hRz (t : unitInterval) (i : ι) : (R t i).z (w i) = t.val * (P i).z (w i) :=
    (hq' i).2.1 t
  have h1 : R 1 = P := funext fun i => (hq' i).2.2.1
  have hk (i : ι) : Continuous (fun t => (R t i).k) := (hq' i).2.2.2.1
  have hb (i : ι) : Continuous (fun t => (R t i).b) := (hq' i).2.2.2.2
  have h0 : Best (R 0) w := by
    apply (fixed_path_best_z (R 0) w hr hw (hRc 0)).mpr
    intro i j
    rw [hRz, hRz]
    simp
  have hpos (t : unitInterval) (ht : 0 < t) : r < pathMaximum w (R t) := by
    by_contra! hle
    have hbest : Best (R t) w := fun y hy =>
      ((path_maximum_attained w (R t) hw hs).1 y hy).trans
        (hle.trans_eq (common_total (R t) w r hs (hRc t)).symm)
    have hz := (fixed_path_best_z (R t) w hr hw (hRc t)).mp hbest
    have hbp : Best P w := by
      apply (fixed_path_best_z P w hr hw hc).mpr
      intro i j
      have he := hz i j
      rw [hRz, hRz] at he
      exact mul_left_cancel₀ (unitInterval.coe_pos.mpr ht).ne' he
    obtain ⟨x, hx, hx'⟩ := (path_maximum_attained w P hw hs).2
    exact not_le_of_gt hg ((hx'.trans (hbp x hx)).trans_eq (common_total P w r hs hc))
  have hslack := fixed_path_slack R w m 0 hw hs hk hb
    (unique_best hw (stationary hw h0)) (fun i => hl.trans_eq (hRc 0 i).symm)
  haveI : (𝓝[>] (0 : unitInterval)).NeBot :=
    nhdsWithin_Ioi_neBot' ⟨1, show (0 : unitInterval) < 1 from
      unitInterval.coe_pos.mp (show (0 : ℝ) < 1 from one_pos)⟩ le_rfl
  obtain ⟨a, ha, ha'⟩ := ((eventually_mem_nhdsWithin (a := (0 : unitInterval)) (s := Ioi 0)).and
    (eventually_nhdsWithin_of_eventually_nhds hslack)).exists
  have ha0 : 0 < a := ha
  have haM : pathMaximum w (R a) ≤ floorPathMax (R a) w m := by
    obtain ⟨x, hx, hmax⟩ := (path_maximum_attained w (R a) hw hs).2
    have hf := (floor_path_respects (R a) x m hx.2).mpr (fun i => (ha' x hx hmax i).le)
    exact hmax.trans ((floor_path_attained (R a) w hr1 hm hl.le hw hs (hRc a)).1 x ⟨hx, hf⟩)
  have hM := floor_path_maximum_continuous R w (fun _ => m) hr1
    (fun _ => hm) (fun _ => hl.le) hw hs hRc hk hb continuous_const
  have hU := path_maximum_continuous w R hs hk hb
  let F := fun t => floorPathMax (R t) w m - r - c * (pathMaximum w (R t) - r)
  have hF : Continuous F :=
    (hM.sub continuous_const).sub (continuous_const.mul (hU.sub continuous_const))
  have hFa : 0 ≤ F a :=
    sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr (hpos a ha0).le) hc1).trans
      (sub_le_sub_right haM r))
  have hF1 : F 1 ≤ 0 := by
    unfold F
    rw [h1]
    exact sub_nonpos.mpr hq
  -- Retract the parameter interval to [a,1] so the root cannot be at zero.
  have hp : Continuous (fun t : unitInterval => max a t) := continuous_const.max continuous_id
  have ha1 : a ≤ 1 := a.property.2
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 a (hF.comp hp)
    (show (0 : ℝ) ∈ Icc (F (max a 1)) (F (max a a)) by
      rw [max_eq_right ha1, max_self]
      exact ⟨hF1, hFa⟩)
  exact ⟨R (max a t), hRc _, hpos _ (ha0.trans_le (le_max_left _ _)), sub_eq_zero.mp ht⟩

end Outlet.Extreme
