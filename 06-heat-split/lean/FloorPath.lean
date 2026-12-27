import FloorCore
import ExtremeTwo

/-! Continuity and intermediate values of the maximum heat under a minimum
cold outlet. The allowed set of allocations varies with the equipment. -/
noncomputable section
namespace Outlet.Extreme
open Set
open scoped Topology

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The duty form of the constraint remains valid at zero flow. -/
theorem floor_path_respects (P : ι → UnitHX) (x : ι → ℝ) (m : ℝ)
    (hn : ∀ i, 0 ≤ x i) :
    respects P m x ↔ ∀ i, x i * m ≤ (P i).Q (x i) := by
  constructor
  · intro h i
    rcases (hn i).eq_or_lt with h0 | hp
    · simp [UnitHX.Q, ← h0]
    exact mul_le_mul_of_nonneg_left (h i hp) hp.le
  · intro h i hi
    exact le_of_not_gt fun hgt => not_lt_of_ge (h i) (mul_lt_mul_of_pos_left hgt hi)

/-- The floor may vary continuously along with the equipment. -/
theorem floor_path_graph {X : Type*} [TopologicalSpace X]
    (P : X → ι → UnitHX) (w : ι → ℝ) (m v : X → ℝ)
    (hk : ∀ i, Continuous (fun t => (P t i).k))
    (hb : ∀ i, Continuous (fun t => (P t i).b))
    (hm : Continuous m) (hv : Continuous v) :
    IsClosed {z : X × {x // feasible w x} |
      respects (P z.1) (m z.1) z.2.val ∧ v z.1 ≤ total (P z.1) z.2.val} := by
  have hc : IsClosed {z : X × {x // feasible w x} |
      respects (P z.1) (m z.1) z.2.val} := by
    simp_rw [fun z : X × {x // feasible w x} =>
      floor_path_respects (P z.1) z.2.val (m z.1) z.2.property.2]
    rw [setOf_forall]
    apply isClosed_iInter
    intro i
    have hx : Continuous (fun z : X × {x // feasible w x} => z.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact isClosed_le (hx.mul (hm.comp continuous_fst))
      (path_duty_continuous (X := X × {x // feasible w x})
        (fun z => P z.1 i) (fun z => z.2.val i) ((hk i).comp continuous_fst)
        ((hb i).comp continuous_fst) hx (fun z => z.2.property.2 i))
  exact hc.inter (isClosed_le (hv.comp continuous_fst) (path_total_continuous w P hk hb))

/-- Projection is closed because all trial flows lie in a single compact simplex. -/
theorem floor_path_closed {X : Type*} [TopologicalSpace X]
    (P : X → ι → UnitHX) (w : ι → ℝ) (m : X → ℝ) (v : ℝ)
    (hs : (∑ i, w i) = 1)
    (hk : ∀ i, Continuous (fun t => (P t i).k))
    (hb : ∀ i, Continuous (fun t => (P t i).b)) (hm : Continuous m) :
    IsClosed {t | ∃ x ∈ permitted (P t) w (m t), v ≤ total (P t) x} := by
  letI : CompactSpace {x // feasible w x} :=
    isCompact_iff_compactSpace.mp (path_feasible_compact w hs)
  have h := isClosedMap_fst_of_compactSpace _
    (floor_path_graph P w m (fun _ => v) hk hb hm continuous_const)
  convert h using 1
  symm
  ext t
  constructor
  · rintro ⟨⟨u, x⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨x.val, ⟨x.property, hx⟩, hy⟩
  · rintro ⟨x, ⟨hf, hx⟩, hy⟩
    exact ⟨⟨t, ⟨x, hf⟩⟩, ⟨hx, hy⟩, rfl⟩

def floorPathMax (P : ι → UnitHX) (w : ι → ℝ) (m : ℝ) : ℝ :=
  sSup (total P '' permitted P w m)

theorem floor_path_attained (P : ι → UnitHX) (w : ι → ℝ) {r m : ℝ}
    (hr1 : r < 1) (hm : 0 < m) (hl : m ≤ r) (hw : ∀ i, 0 < w i)
    (hs : (∑ i, w i) = 1) (hc : ∀ i, (P i).cold (w i) = r) :
    (∀ x ∈ permitted P w m, total P x ≤ floorPathMax P w m) ∧
      ∃ x ∈ permitted P w m, floorPathMax P w m ≤ total P x := by
  have hne : (permitted P w m).Nonempty :=
    ⟨w, ⟨rfl, fun i => (hw i).le⟩, fun i _ => hl.trans_eq (hc i).symm⟩
  have hsubset : permitted P w m ⊆ stdSimplex ℝ ι :=
    fun _ h => ⟨h.1.2, h.1.1.trans hs⟩
  obtain ⟨x, hx, he, ha⟩ :=
    (compact_permitted P w ⟨hm, hl.trans_lt hr1⟩ hs).exists_sSup_image_eq_and_ge
      hne ((optimum_total_continuous P).mono hsubset)
  exact ⟨fun y hy => (ha y hy).trans_eq he.symm, x, hx, he.le⟩

/-- Move slightly from a strictly improving allocation towards the nominal
split. The new witness still beats v and all its constraints have slack.
At m = r the assumed improvement is impossible. -/
theorem floor_path_strict (P : ι → UnitHX) (w x : ι → ℝ) {r m v : ℝ}
    (hr1 : r < 1) (hm : 0 < m) (hl : m ≤ r) (hw : ∀ i, 0 < w i)
    (hs : (∑ i, w i) = 1) (hc : ∀ i, (P i).cold (w i) = r)
    (hv : r ≤ v) (hx : x ∈ permitted P w m) (hV : v < total P x) :
    ∃ y, feasible w y ∧ (∀ i, y i * m < (P i).Q (y i)) ∧ v < total P y := by
  have hmi : m ∈ Ioo (0:ℝ) 1 := ⟨hm, hl.trans_lt hr1⟩
  have hcap := (rate_cap P x hmi).mp hx.2
  have hwQ := common_total P w r hs hc
  have hlt : m < r := by
    rcases hl.eq_or_lt with he | he
    · have hle (i : ι) : x i ≤ w i := by
        have h := hcap i
        rw [he, ← hc i, equal_flow_cold (P i) (hw i)] at h
        exact h
      have hsum := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hx.1.1
      have heq : x = w := funext fun i => hsum i (Finset.mem_univ i)
      rw [heq, hwQ] at hV
      exact False.elim (not_lt_of_ge hv hV)
    · exact he
  let y := fun (t : ℝ) i => (1-t)*w i + t*x i
  have hy (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : feasible w (y t) := by
    refine ⟨?_, fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hw i).le)
      (mul_nonneg ht.1 (hx.1.2 i))⟩
    simp only [y, Finset.sum_add_distrib, ← Finset.mul_sum, hx.1.1]
    ring
  have hQ : ContinuousOn (fun t => total P (y t)) (Icc (0:ℝ) 1) := by
    have hcy : Continuous y := by
      apply continuous_pi
      intro i
      unfold y
      fun_prop
    exact (optimum_total_continuous P).comp hcy.continuousOn
      (fun t ht => ⟨(hy t ht).2, (hy t ht).1.trans hs⟩)
  obtain ⟨a, ha, ha'⟩ := exists_between hV
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo zero_le_one hQ
    (show a ∈ Ioo (total P (y 0)) (total P (y 1)) by
      rw [show y 0 = w by ext i; simp [y], show y 1 = x by ext i; simp [y], hwQ]
      exact ⟨hv.trans_lt ha, ha'⟩)
  refine ⟨y t, hy t ⟨ht.1.le, ht.2.le⟩, ?_, ha.trans_eq he.symm⟩
  intro i
  have hp : 0 < y t i := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (hw i))
    (mul_nonneg ht.1.le (hx.1.2 i))
  have hwcap : w i < equalFlow (P i) m := by
    have h := equal_flow_anti (P i) hmi ⟨hm.trans_le hl, hr1⟩ hlt
    rw [← hc i, equal_flow_cold (P i) (hw i)] at h
    exact h
  have hlt' : y t i < equalFlow (P i) m := by
    unfold y
    linarith only [mul_lt_mul_of_pos_left hwcap (sub_pos.mpr ht.2),
      mul_le_mul_of_nonneg_left (hcap i) ht.1.le]
  apply mul_lt_mul_of_pos_left _ hp
  exact (equal_flow_spec (P i) hmi).2.symm.trans_lt ((P i).cold_anti hp hlt')

/-- Strict superlevel sets are open. The witness found at t can be kept
unchanged for all nearby parameter values. -/
theorem floor_path_open {X : Type*} [TopologicalSpace X]
    (P : X → ι → UnitHX) (w : ι → ℝ) (m : X → ℝ) {r : ℝ} (v : ℝ)
    (hr1 : r < 1) (hm : ∀ t, 0 < m t) (hl : ∀ t, m t ≤ r)
    (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1)
    (hc : ∀ t i, (P t i).cold (w i) = r)
    (hk : ∀ i, Continuous (fun t => (P t i).k))
    (hb : ∀ i, Continuous (fun t => (P t i).b)) (hmc : Continuous m) :
    IsOpen {t | ∃ x ∈ permitted (P t) w (m t), v < total (P t) x} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro t ⟨x, hx, hV⟩
  rcases lt_or_ge v r with hv | hv
  · refine ⟨univ, ?_, isOpen_univ, mem_univ _⟩
    intro s _
    refine ⟨w, ⟨⟨rfl, fun i => (hw i).le⟩, fun i _ => (hl s).trans_eq (hc s i).symm⟩, ?_⟩
    exact hv.trans_eq (common_total (P s) w r hs (hc s)).symm
  obtain ⟨y, hy, hyc, hyV⟩ :=
    floor_path_strict (P t) w x hr1 (hm t) (hl t) hw hs (hc t) hv hx hV
  let U := {s | ∀ i, y i * m s < (P s i).Q (y i)}
  have hU : IsOpen U := by
    unfold U
    rw [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (continuous_const.mul hmc) (path_duty_continuous
      (fun s => P s i) (fun _ => y i) (hk i) (hb i) continuous_const (fun _ => hy.2 i))
  have ht : Continuous (fun s => total (P s) y) :=
    (path_total_continuous w P hk hb).comp (.prodMk_left (⟨y, hy⟩ : {x // feasible w x}))
  refine ⟨U ∩ {s | v < total (P s) y}, ?_, hU.inter (isOpen_lt continuous_const ht),
    hyc, hyV⟩
  rintro s ⟨h₁, h₂⟩
  exact ⟨y, ⟨hy, (floor_path_respects (P s) y (m s) hy.2).mpr
    (fun i => (h₁ i).le)⟩, h₂⟩

/-- The optimum varies continuously with the equipment and floor, including
the endpoint m = r where only the nominal split remains feasible. -/
theorem floor_path_maximum_continuous {X : Type*} [TopologicalSpace X]
    (P : X → ι → UnitHX) (w : ι → ℝ) (m : X → ℝ) {r : ℝ}
    (hr1 : r < 1) (hm : ∀ t, 0 < m t) (hl : ∀ t, m t ≤ r)
    (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1)
    (hc : ∀ t i, (P t i).cold (w i) = r)
    (hk : ∀ i, Continuous (fun t => (P t i).k))
    (hb : ∀ i, Continuous (fun t => (P t i).b)) (hmc : Continuous m) :
    Continuous (fun t => floorPathMax (P t) w (m t)) := by
  have hmax (t : X) := floor_path_attained (P t) w hr1 (hm t) (hl t) hw hs (hc t)
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_order.mpr
  constructor
  · intro v hv
    obtain ⟨x, hx, h⟩ := (hmax t).2
    have hU := floor_path_open P w m v hr1 hm hl hw hs hc hk hb hmc
    have hmem := hU.mem_nhds (x := t) ⟨x, hx, hv.trans_le h⟩
    filter_upwards [hmem] with s hs'
    obtain ⟨y, hy, hV⟩ := hs'
    exact hV.trans_le ((hmax s).1 y hy)
  · intro v hv
    have hU := (floor_path_closed P w m v hs hk hb hmc).isOpen_compl
    have hmem : {s | ∃ x ∈ permitted (P s) w (m s), v ≤ total (P s) x}ᶜ ∈ 𝓝 t := by
      apply hU.mem_nhds
      rintro ⟨x, hx, h⟩
      exact not_le_of_gt hv (h.trans ((hmax t).1 x hx))
    filter_upwards [hmem] with s hs'
    obtain ⟨y, hy, h⟩ := (hmax s).2
    exact lt_of_not_ge (fun hV => hs' ⟨y, hy, hV.trans h⟩)

/-- The maximizing split is itself continuous. Its graph is closed in the
product with the fixed compact simplex, even if different constraints bind. -/
theorem floor_path_optimizer_continuous {X : Type*} [TopologicalSpace X]
    (P : X → ι → UnitHX) (w : ι → ℝ) (m : X → ℝ) {r : ℝ}
    (hr1 : r < 1) (hm : ∀ t, 0 < m t) (hl : ∀ t, m t ≤ r)
    (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1)
    (hc : ∀ t i, (P t i).cold (w i) = r)
    (hk : ∀ i, Continuous (fun t => (P t i).k))
    (hb : ∀ i, Continuous (fun t => (P t i).b)) (hmc : Continuous m) :
    ∃ y : X → ι → ℝ, Continuous y ∧ ∀ t, y t ∈ permitted (P t) w (m t) ∧
      (∀ i, 0 < y t i) ∧
      ∀ x ∈ permitted (P t) w (m t), x ≠ y t → total (P t) x < total (P t) (y t) := by
  have hn (t : X) : (permitted (P t) w (m t)).Nonempty :=
    ⟨w, ⟨rfl, fun i => (hw i).le⟩, fun i _ => (hl t).trans_eq (hc t i).symm⟩
  choose y hy using fun t => floor_optimum (P t) w ⟨hm t, (hl t).trans_lt hr1⟩ hs (hn t)
  refine ⟨y, ?_, hy⟩
  have hM := floor_path_maximum_continuous P w m hr1 hm hl hw hs hc hk hb hmc
  have hG := floor_path_graph P w m _ hk hb hmc hM
  have hmax (t : X) := floor_path_attained (P t) w hr1 (hm t) (hl t) hw hs (hc t)
  letI : CompactSpace {x // feasible w x} :=
    isCompact_iff_compactSpace.mp (path_feasible_compact w hs)
  apply continuous_iff_isClosed.mpr
  intro S hS
  have hc' : Continuous (fun z : X × {x // feasible w x} => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have h := isClosedMap_fst_of_compactSpace _ (hG.inter (hS.preimage hc'))
  convert h using 1
  ext t
  constructor
  · intro ht
    have htop : floorPathMax (P t) w (m t) ≤ total (P t) (y t) := by
      obtain ⟨x, hx, hb'⟩ := (hmax t).2
      by_cases he : x = y t
      · exact he ▸ hb'
      exact hb'.trans ((hy t).2.2 x hx he).le
    exact ⟨⟨t, ⟨y t, (hy t).1.1⟩⟩, ⟨⟨(hy t).1.2, htop⟩, ht⟩, rfl⟩
  · rintro ⟨⟨u, x⟩, ⟨⟨hc'', hv⟩, hx⟩, rfl⟩
    have he : x.val = y u := by
      by_contra hne
      exact not_lt_of_ge (((hmax u).1 _ (hy u).1).trans hv)
        ((hy u).2.2 x.val ⟨x.property, hc''⟩ hne)
    change y u ∈ S
    rw [← he]
    exact hx

/-- Every duty between the nominal reference and a witnessed feasible duty
is an attained optimum for some equipment with the same nominal split. -/
theorem floor_path_value {ι : Type*} [Fintype ι]
    (P : ι → UnitHX) (w : ι → ℝ) (r m v : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hm : 0 < m) (hl : m < r) (hw : ∀ i, 0 < w i) (hs : (∑ i, w i) = 1)
    (hc : ∀ i, (P i).cold (w i) = r) (hv : r ≤ v)
    (hx : ∃ x ∈ permitted P w m, v ≤ total P x) :
    ∃ R : ι → UnitHX, (∀ i, (R i).cold (w i) = r) ∧
      (∀ x ∈ permitted R w m, total R x ≤ v) ∧ ∃ x ∈ permitted R w m, v ≤ total R x := by
  choose q hq using fun i => path_unit (P i) (hw i) hr hr1 (hc i)
  let R := fun t i => q i t
  have hRc (t : unitInterval) (i : ι) : (R t i).cold (w i) = r := (hq i).1 t
  have h0 : Best (R 0) w := by
    apply (best_iff_hot hw (fun i j => (hRc 0 i).trans (hRc 0 j).symm)).mpr
    have hz (i : ι) : (R 0 i).z (w i) = 0 := ((hq i).2.1 0).trans (zero_mul _)
    intro i j
    rw [(R 0 i).terminal_gaps (hw i), (R 0 j).terminal_gaps (hw j), hz, hz, hRc, hRc]
  have h1 : R 1 = P := funext fun i => (hq i).2.2.1
  have hM := floor_path_maximum_continuous R w (fun _ => m) hr1
    (fun _ => hm) (fun _ => hl.le) hw hs hRc
    (fun i => (hq i).2.2.2.1) (fun i => (hq i).2.2.2.2) continuous_const
  have hmax (t : unitInterval) := floor_path_attained (R t) w hr1 hm hl.le hw hs (hRc t)
  have hL : floorPathMax (R 0) w m ≤ v := by
    obtain ⟨x, hfx, h⟩ := (hmax 0).2
    exact (h.trans (h0 x hfx.1)).trans ((common_total (R 0) w r hs (hRc 0)).le.trans hv)
  have hU : v ≤ floorPathMax (R 1) w m := by
    rw [← h1] at hx
    obtain ⟨x, hfx, h⟩ := hx
    exact h.trans ((hmax 1).1 x hfx)
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hM
    (show v ∈ Icc (floorPathMax (R 0) w m) (floorPathMax (R 1) w m) from ⟨hL, hU⟩)
  refine ⟨R t, hRc t, ?_⟩
  rw [← ht]
  exact hmax t

end Outlet.Extreme

