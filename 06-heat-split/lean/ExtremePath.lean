import ExtremeLimit

/-! The maximum duty, including shut-down branches, takes every intermediate
value along a continuous change of equipment that fixes the nominal split
and all nominal cold outlets. The argument applies to any finite index type. -/
noncomputable section
namespace Outlet.Extreme
open Real Adjust Set Filter
open scoped Topology

/-- Joint continuity of the heat duty. The uniform bound by x is what
allows the cold flow to vanish while the equipment also changes. -/
theorem path_duty_continuous {X : Type*} [TopologicalSpace X]
    (p : X → UnitHX) (x : X → ℝ)
    (hk : Continuous fun y => (p y).k) (hb : Continuous fun y => (p y).b)
    (hx : Continuous x) (hn : ∀ y, 0 ≤ x y) :
    Continuous fun y => (p y).Q (x y) := by
  have hq (y : X) : 0 ≤ (p y).Q (x y) ∧ (p y).Q (x y) ≤ x y := by
    rcases (hn y).eq_or_lt with h | h
    · simp [UnitHX.Q, ← h]
    obtain ⟨hl, hu⟩ := (p y).cold_bounds h
    exact ⟨(mul_pos h hl).le, (mul_lt_of_lt_one_right h hu).le⟩
  apply continuous_iff_continuousAt.mpr
  intro y
  rcases (hn y).eq_or_lt with h | h
  · have he : (p y).Q (x y) = 0 := by simp [UnitHX.Q, ← h]
    change Tendsto (fun z => (p z).Q (x z)) (𝓝 y) (𝓝 ((p y).Q (x y)))
    rw [he]
    have ht : Tendsto x (𝓝 y) (𝓝 0) := h.symm ▸ hx.tendsto y
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun z => (hq z).1) (fun z => (hq z).2)
  · have ha : ContinuousAt (fun z => (p z).a (x z)) y :=
      hk.continuousAt.mul (hx.continuousAt.inv₀ h.ne')
    have hz : ContinuousAt (fun z => (p z).z (x z)) y := ha.sub hb.continuousAt
    have ho : ContinuousAt (fun z => (p z).odds (x z)) y :=
      ha.mul ((E_diff _).continuousAt.comp hz)
    exact hx.continuousAt.mul (ho.div (continuousAt_const.add ho)
      (add_pos one_pos ((p y).odds_pos h)).ne')

variable {ι : Type*} [Fintype ι]

theorem path_feasible_compact (w : ι → ℝ) (hs : (∑ i, w i) = 1) :
    IsCompact {x | feasible w x} := by
  have h : IsCompact (Icc (0 : ι → ℝ) 1) := isCompact_Icc
  apply h.of_isClosed_subset
  · have hc : Continuous (fun x : ι → ℝ => ∑ i, x i) :=
      continuous_finset_sum _ fun i _ => continuous_apply i
    exact (isClosed_eq hc (continuous_const (y := ∑ i, w i))).inter
      (isClosed_Ici (a := (0 : ι → ℝ)))
  · intro x hx
    refine ⟨hx.2, fun i => ?_⟩
    have hl : x i ≤ ∑ j, x j :=
      Finset.single_le_sum (fun j _ => hx.2 j) (Finset.mem_univ i)
    exact hl.trans_eq (hx.1.trans hs)

/-- Maximum of total heat on the entire simplex. -/
def pathMaximum (w : ι → ℝ) (P : ι → UnitHX) : ℝ :=
  sSup ((fun x : {x // feasible w x} => total P x.val) '' univ)

theorem path_total_continuous {X : Type*} [TopologicalSpace X]
    (w : ι → ℝ) (P : X → ι → UnitHX)
    (hk : ∀ i, Continuous (fun t => (P t i).k))
    (hb : ∀ i, Continuous (fun t => (P t i).b)) :
    Continuous (fun z : X × {x // feasible w x} => total (P z.1) z.2.val) := by
  unfold total
  apply continuous_finset_sum
  intro i _
  exact path_duty_continuous (X := X × {x // feasible w x})
    (fun z => P z.1 i) (fun z => z.2.val i)
    ((hk i).comp continuous_fst) ((hb i).comp continuous_fst)
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    (fun z => z.2.property.2 i)

theorem path_maximum_continuous {X : Type*} [TopologicalSpace X]
    (w : ι → ℝ) (P : X → ι → UnitHX) (hs : (∑ i, w i) = 1)
    (hk : ∀ i, Continuous (fun t => (P t i).k))
    (hb : ∀ i, Continuous (fun t => (P t i).b)) :
    Continuous (fun t => pathMaximum w (P t)) := by
  exact (isCompact_iff_isCompact_univ.mp (path_feasible_compact w hs)).continuous_sSup
    (f := fun (t : X) (x : {x // feasible w x}) => total (P t) x.val)
    (path_total_continuous w P hk hb)

theorem path_maximum_attained (w : ι → ℝ) (P : ι → UnitHX)
    (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1) :
    (∀ x, feasible w x → total P x ≤ pathMaximum w P) ∧
    ∃ x, feasible w x ∧ pathMaximum w P ≤ total P x := by
  have hc : Continuous (fun x : {x // feasible w x} => total P x.val) :=
    (path_total_continuous w (fun _ : Unit => P)
      (fun _ => continuous_const) (fun _ => continuous_const)).comp (.prodMk_right ())
  have hn : (univ : Set {x // feasible w x}).Nonempty :=
    ⟨⟨w, rfl, fun i => (hw i).le⟩, mem_univ _⟩
  obtain ⟨x, _, he, hm⟩ :=
    (isCompact_iff_isCompact_univ.mp (path_feasible_compact w hs)).exists_sSup_image_eq_and_ge
      hn hc.continuousOn
  refine ⟨fun y hy => ?_, x.val, x.property, he.le⟩
  exact (hm ⟨y, hy⟩ (mem_univ _)).trans_eq he.symm

/-- At fixed flow, the cold outlet and the logarithm of the terminal-gap
ratio uniquely determine the finite exchanger. -/
theorem path_unit_eq {p q : UnitHX} {w : ℝ} (hw : 0 < w)
    (hc : p.cold w = q.cold w) (hz : p.z w = q.z w) : p = q := by
  have ha : p.a w = q.a w :=
    le_antisymm (UnitHX.a_le hw hw hc.symm hz.ge) (UnitHX.a_le hw hw hc hz.le)
  have hk : p.k = q.k := mul_right_cancel₀ (inv_pos.mpr hw).ne' ha
  have hb : p.b = q.b := by
    unfold UnitHX.z at hz
    linarith only [hz, ha]
  have hv : p.v = q.v := by
    rw [UnitHX.b, UnitHX.b, hk, div_eq_div_iff p.hv.ne' q.hv.ne'] at hb
    exact (mul_left_cancel₀ q.hk.ne' hb).symm
  cases p
  cases q
  simp only at hk hv
  subst_vars
  rfl

/-- Interpolate in the nominal log terminal-gap ratio. No interpolation of
the physical conductances or hot flow rates is assumed. -/
theorem path_unit (p : UnitHX) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) (hr1 : r < 1)
    (hc : p.cold w = r) :
    ∃ q : unitInterval → UnitHX, (∀ t, (q t).cold w = r) ∧
      (∀ t, (q t).z w = t.val * p.z w) ∧ q 1 = p ∧
      Continuous (fun t => (q t).k) ∧ Continuous (fun t => (q t).b) := by
  have hz : p.z w < logRise r := by
    rw [← exp_lt_exp, logRise, exp_neg, exp_log (sub_pos.mpr hr1), ← one_div,
      lt_div_iff₀ (sub_pos.mpr hr1), ← hc, ← p.terminal_gaps hw, UnitHX.hot]
    exact sub_lt_self _ (div_pos (mul_pos hw (p.cold_bounds hw).1) p.hv)
  have hzt (t : unitInterval) : t.val * p.z w < logRise r := by
    rcases le_total (p.z w) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos t.property.1 h).trans_lt (limit_log_pos hr hr1)
    · exact (mul_le_of_le_one_left h t.property.2).trans_lt hz
  choose q hq using fun t => limit_realize r w _ hr hr1 hw (hzt t)
  have hE : Continuous E := continuous_iff_continuousAt.mpr fun u => (E_diff u).continuousAt
  have hZ : Continuous (fun t : unitInterval => t.val * p.z w) :=
    continuous_subtype_val.mul continuous_const
  have hA : Continuous (fun t => (q t).a w) := by
    simp_rw [fun t => (hq t).2.2]
    exact continuous_const.div (hE.comp hZ) (fun _ => (E_pos _).ne')
  refine ⟨q, fun t => (hq t).1, fun t => (hq t).2.1, ?_, ?_, ?_⟩
  · apply path_unit_eq hw ((hq 1).1.trans hc.symm)
    rw [(hq 1).2.1]
    exact one_mul _
  · have he (t : unitInterval) : (q t).k = (q t).a w * w := by
      unfold UnitHX.a
      field_simp
    simp_rw [he]
    exact hA.mul continuous_const
  · have he (t : unitInterval) : (q t).b = (q t).a w - t.val * p.z w := by
      rw [← (hq t).2.1, UnitHX.z, sub_sub_cancel]
    simp_rw [he]
    exact hA.sub hZ

/-- The same range argument works for a finite network of arbitrary size. -/
theorem path_value_finite (P : ι → UnitHX) (w : ι → ℝ) (r v : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1)
    (hc : ∀ i, (P i).cold (w i) = r) (hv : r ≤ v)
    (hx : ∃ x, feasible w x ∧ v ≤ total P x) :
    ∃ R : ι → UnitHX, (∀ i, (R i).cold (w i) = r) ∧
      (∀ x, feasible w x → total R x ≤ v) ∧ ∃ x, feasible w x ∧ v ≤ total R x := by
  choose q hq using fun i => path_unit (P i) (hw i) hr hr1 (hc i)
  let R := fun t i => q i t
  have hRc (t : unitInterval) (i : ι) : (R t i).cold (w i) = r := (hq i).1 t
  have h0 : Best (R 0) w := by
    apply (best_iff_hot hw (fun i j => (hRc 0 i).trans (hRc 0 j).symm)).mpr
    have hz (i : ι) : (R 0 i).z (w i) = 0 := ((hq i).2.1 0).trans (zero_mul _)
    intro i j
    rw [(R 0 i).terminal_gaps (hw i), (R 0 j).terminal_gaps (hw j), hz, hz, hRc, hRc]
  have h1 : R 1 = P := funext fun i => (hq i).2.2.1
  have hM := path_maximum_continuous w R hs
    (fun i => (hq i).2.2.2.1) (fun i => (hq i).2.2.2.2)
  have hl : pathMaximum w (R 0) ≤ v := by
    obtain ⟨x, hfx, hm⟩ := (path_maximum_attained w (R 0) hw hs).2
    have he : total (R 0) w = r := by
      simp_rw [total, UnitHX.Q, hRc, ← Finset.sum_mul, hs, one_mul]
    exact (hm.trans (h0 x hfx)).trans (he.le.trans hv)
  have hu : v ≤ pathMaximum w (R 1) := by
    rw [h1]
    obtain ⟨x, hfx, hm⟩ := hx
    exact hm.trans ((path_maximum_attained w P hw hs).1 x hfx)
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hM
    (show v ∈ Icc (pathMaximum w (R 0)) (pathMaximum w (R 1)) from ⟨hl, hu⟩)
  refine ⟨R t, hRc t, ?_⟩
  rw [← ht]
  exact path_maximum_attained w (R t) hw hs

theorem path_value (P : Bool → UnitHX) (w : Bool → ℝ) (r v : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1)
    (hc : ∀ i, (P i).cold (w i) = r) (hv : r ≤ v)
    (hx : ∃ x, feasible w x ∧ v ≤ total P x) :
    ∃ R : Bool → UnitHX, (∀ i, (R i).cold (w i) = r) ∧
      (∀ x, feasible w x → total R x ≤ v) ∧ ∃ x, feasible w x ∧ v ≤ total R x :=
  path_value_finite P w r v hr hr1 hw hs hc hv hx

end Outlet.Extreme

