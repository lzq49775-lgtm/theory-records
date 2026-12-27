import AdjustLaws
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
namespace Adjust
open Finset

variable {σ ι : Type*} {H k p : σ → ℝ} {A L : σ → ℝ → ℝ} {l : List σ}
  {s w a : ℝ} {t : σ}

/-- A smaller fraction preserves all positive inlet gaps. -/
theorem heating_lower (h : Heating H A l w)
    (hl : ∀ i ∈ l, 0 < L i w ∧ L i w ≤ A i w) :
    Heating H L l w ∧ temp H L l w ≤ temp H A l w := by
  induction l with
  | nil => exact ⟨trivial, le_rfl⟩
  | cons t l ih =>
    obtain ⟨⟨hp, hle⟩, hu⟩ := List.forall_mem_cons.mp hl
    obtain ⟨ha, ht, _, hr⟩ := h
    obtain ⟨hh, hT⟩ := ih ha hu
    refine ⟨⟨hh, hT.trans_lt ht, hp, hle.trans_lt hr⟩, ?_⟩
    simp only [temp, out]
    linarith only [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hT),
      mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (hT.trans ht.le))]

theorem am_heating_up (hk : ∀ t ∈ l, 0 < k t) (hs : 0 < s) (hsw : s ≤ w)
    (h : Heating H (am k) l s) : Heating H (am k) l w := by
  induction l with
  | nil => trivial
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.forall_mem_cons.mp hk
    obtain ⟨ha, hu, _, hr⟩ := h
    have hT := temp_falling hs hsw ha (fun i hi => am_falling (hl i hi))
    exact ⟨ih hl ha, hT.trans_lt hu, am_pos ht (hs.trans_le hsw),
      (am_falling ht hs hsw).trans_lt hr⟩

theorem am_heating_between (hk : ∀ t ∈ l, 0 < k t) (hs : 0 < s)
    (h₁ : Heating H (am k) l 1) (h : Heating H (am k) l s) (ha : 0 ≤ a) (hb : a ≤ 1) :
    Heating H (am k) l (blend a s) := by
  rcases le_total 1 s with h' | h'
  · exact am_heating_up hk one_pos (le_add_of_nonneg_right (mul_nonneg ha (sub_nonneg.mpr h'))) h₁
  · apply am_heating_up hk hs _ h
    unfold blend
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h')]

theorem am_hot_iff (hk : 0 < k t) (hw : 0 < w) :
    F (am k) t w < 1 ↔ arg k t w < 2 := by
  have hd : 0 < k t + (k t + 2)*w := by positivity
  unfold F am arg
  rw [← mul_div_assoc, div_lt_iff₀ hd, div_lt_iff₀ hw]
  constructor <;> intro h <;> linarith only [h]

theorem am_hot_between (hk : 0 < k t) (hs : 0 < s) (hz : 0 < blend a s)
    (h : F (am k) t s < 1) (ha : 0 ≤ a) (hb : a ≤ 1) : F (am k) t (blend a s) < 1 := by
  rw [am_hot_iff hk hs, arg, div_lt_iff₀ hs] at h
  rw [am_hot_iff hk hz, arg, div_lt_iff₀ hz, blend]
  rcases ha.eq_or_lt with h₀ | hp
  · subst a
    norm_num
  · linarith only [mul_lt_mul_of_pos_left h hp, hb]

variable [Fintype ι]

/-- Positive rates, fixed total, positive inlet gaps and both terminal gaps.
The omitted factor of the hot-side temperature drop is 1 because hot and
nominal cold capacities are equal. -/
structure Strict (H : σ → ℝ) (A : σ → ℝ → ℝ) (b : ι → List σ) (x y : ι → ℝ)
    : Prop extends Feasible H A b x y where
  hot : ∀ i, ∀ t ∈ b i, F A t (y i) < 1

structure Design (H k p : σ → ℝ) (b : ι → List σ) (x y : ι → ℝ) : Prop where
  positive : ∀ i, 0 < x i
  capacity : ∀ i, ∀ t ∈ b i, 0 < k t
  prices : ∀ i, Descending p (b i) 0
  initial : ∀ i, Heating H (am k) (b i) 1
  final : Strict H (am k) b x y

variable {b : ι → List σ} {x y : ι → ℝ}

theorem blend_pos_closed (ha : 0 ≤ a) (hb : a ≤ 1) (hs : 0 < s) : 0 < blend a s := by
  unfold blend
  rcases ha.eq_or_lt with rfl | h
  · simp
  · linarith only [mul_pos h hs, hb]

theorem lm_strict (hk : ∀ i, ∀ t ∈ b i, 0 < k t) (h : Feasible H (lm k) b x y) :
    Strict H (lm k) b x y :=
  ⟨h, fun i t ht => lm_hot_gap (hk i t ht) (h.pos i)⟩

theorem path_strict (h : Design H k p b x y) (ha : 0 ≤ a) (hb : a ≤ 1) :
    Strict H (am k) b x (move a y) ∧ Strict H (lm k) b x (move a y) := by
  have hz : ∀ i, 0 < move a y i := fun i => blend_pos_closed ha hb (h.final.pos i)
  have hf := flow_preserved h.final.flow a
  have hh : ∀ i, Heating H (am k) (b i) (move a y i) := fun i =>
    am_heating_between (h.capacity i) (h.final.pos i) (h.initial i) (h.final.heat i) ha hb
  refine ⟨⟨⟨hf, hz, hh⟩, fun i t ht => am_hot_between (h.capacity i t ht) (h.final.pos i)
    (hz i) (h.final.hot i t ht) ha hb⟩, lm_strict h.capacity ⟨hf, hz, ?_⟩⟩
  intro i
  exact (heating_lower (hh i) (L := lm k) (fun t ht =>
    ⟨lm_pos (h.capacity i t ht) (hz i), lm_le_am (h.capacity i t ht) (hz i)⟩)).1

end Adjust
end

/-!
An attained AMTD maximum in the strict physical domain has equal true
marginals. Transfer dᵢ of actual flow means relative increment dᵢ / xᵢ.
-/
noncomputable section
namespace Adjust
open Filter Finset
open scoped Topology

variable {σ ι : Type*} {H k p : σ → ℝ} {s : ℝ} {l : List σ}

theorem am_open (hs : 0 < s) (hk : ∀ t ∈ l, 0 < k t)
    (h : Heating H (am k) l s) (hf : ∀ t ∈ l, F (am k) t s < 1) :
    ContinuousAt (temp H (am k) l) s ∧
      ∀ᶠ u in 𝓝 s, 0 < u ∧ Heating H (am k) l u ∧ ∀ t ∈ l, F (am k) t u < 1 := by
  induction l with
  | nil =>
    exact ⟨continuousAt_const, (lt_mem_nhds hs).mono (fun _ hu => ⟨hu, trivial, by simp⟩)⟩
  | cons t l ih =>
    obtain ⟨ht, hl⟩ := List.forall_mem_cons.mp hk
    obtain ⟨hp, hm⟩ := List.forall_mem_cons.mp hf
    obtain ⟨ha, he, hr, hc⟩ := h
    obtain ⟨hT, hU⟩ := ih hl ha hm
    have hd := am_derivative ht hs
    have hF := (F_deriv hd).continuousAt
    obtain ⟨_, dr, _⟩ := hd
    have hR := dr.continuousAt
    constructor
    · exact hT.add (hR.mul (continuousAt_const.sub hT))
    · filter_upwards [hU, hT.eventually (gt_mem_nhds he), hR.eventually (lt_mem_nhds hr),
        hR.eventually (gt_mem_nhds hc), hF.eventually (gt_mem_nhds hp)] with u hu h₁ h₂ h₃ h₄
      exact ⟨hu.1, ⟨hu.2.1, h₁, h₂, h₃⟩, List.forall_mem_cons.mpr ⟨h₄, hu.2.2⟩⟩

variable [Fintype ι] {b : ι → List σ} {x y : ι → ℝ}

/-- Only total rate and strict approach constraints, no capacity boxes. -/
def MaxAM (H k p : σ → ℝ) (b : ι → List σ) (x y : ι → ℝ) :=
  ∀ v, Strict H (am k) b x v → power H (am k) p b x v ≤ power H (am k) p b x y

theorem variation (h : Design H k p b x y) (hy : MaxAM H k p b x y)
    (d : ι → ℝ) (hd : ∑ i, d i = 0) :
    ∑ i, grad H (am k) (amD k) p (b i) (y i) * d i = 0 := by
  let u := fun (z : ℝ) (i : ι) => y i + z * (d i / x i)
  have hu : ∀ i, HasDerivAt (fun z => u z i) (d i / x i) 0 := by
    intro i
    simpa [u] using (((hasDerivAt_id' (0:ℝ)).mul_const (d i / x i)).const_add (y i))
  have h₀ : u 0 = y := by ext; simp [u]
  have hf : ∀ z, ∑ i, x i * u z i = ∑ i, x i := by
    intro z
    calc
      _ = ∑ i, (x i * y i + z * d i) := by
        apply sum_congr rfl
        intro i _
        dsimp [u]
        rw [mul_add, mul_left_comm (x i) z, mul_div_cancel₀ _ (h.positive i).ne']
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hd, mul_zero, add_zero, h.final.flow]
  have he : ∀ᶠ z in 𝓝 (0:ℝ), ∀ i, 0 < u z i ∧ Heating H (am k) (b i) (u z i) ∧
      ∀ t ∈ b i, F (am k) t (u z i) < 1 := by
    apply eventually_all.mpr
    intro i
    have ht : ∀ᶠ z in 𝓝 (u 0 i), 0 < z ∧ Heating H (am k) (b i) z ∧
        ∀ t ∈ b i, F (am k) t z < 1 := by
      rw [h₀]
      exact (am_open (h.final.pos i) (h.capacity i) (h.final.heat i) (h.final.hot i)).2
    exact (hu i).continuousAt.eventually ht
  have hm : IsLocalMax (fun z => power H (am k) p b x (u z)) 0 := by
    change ∀ᶠ z in 𝓝 (0:ℝ), power H (am k) p b x (u z) ≤ power H (am k) p b x (u 0)
    rw [h₀]
    filter_upwards [he] with z hz
    exact hy _ ⟨⟨hf z, fun i => (hz i).1, fun i => (hz i).2.1⟩, fun i => (hz i).2.2⟩
  apply hm.hasDerivAt_eq_zero
  apply HasDerivAt.sum (A := fun i z => x i * value H (am k) p (b i) (u z i))
  intro i _
  have hv : HasDerivAt (value H (am k) p (b i))
      (grad H (am k) (amD k) p (b i) (y i)) (u 0 i) := by
    rw [h₀]
    exact value_deriv H p (fun t ht => am_derivative (h.capacity i t ht) (h.final.pos i))
  convert (hv.comp 0 (hu i)).const_mul (x i) using 1
  rw [mul_left_comm, mul_div_cancel₀ _ (h.positive i).ne']

theorem stationary [Nonempty ι] (h : Design H k p b x y) (hy : MaxAM H k p b x y) :
    ∃ g, ∀ i, grad H (am k) (amD k) p (b i) (y i) = g := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨grad H (am k) (amD k) p (b j) (y j), ?_⟩
  intro i
  let d := fun v => (if v = i then (1:ℝ) else 0) - (if v = j then 1 else 0)
  have hd : ∑ v, d v = 0 := by simp [d, sum_sub_distrib]
  have hv := variation h hy d hd
  simpa [d, mul_sub, sum_sub_distrib, sub_eq_zero] using hv

end Adjust
end

noncomputable section
namespace Adjust

/-- An explicit choice without a scalar solve. -/
def direct (K d : ℝ) := (6-d) / (6-d + 2*scale K)

theorem direct_safe {K d : ℝ} (hd : 0 < d) (hd' : d ≤ 2) (hK : d ≤ K) :
    Safe K d (direct K d) := by
  have hp := scale_pos (hd.trans_le hK)
  have hu : 0 < 6-d := by linarith only [hd']
  have hv : 0 < 6-d + 2*scale K := by positivity
  have ha : 0 < direct K d := div_pos hu hv
  have hb : direct K d < 1 := (div_lt_one hv).mpr (by linarith only [hp])
  have he : beta (direct K d) * (6-d) = 2*scale K := by
    unfold beta direct
    field_simp
  refine ⟨hd, hd', hK, ha, hb, ?_, ?_⟩
  · rw [he]
    exact mul_le_mul_of_nonneg_left (scale_mono hd hK) (by norm_num)
  · rw [← he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (cap_le hd ha hb hK) 6)
      (beta_pos ha hb).le

variable {σ ι : Type*} [Fintype ι] {H k p : σ → ℝ} {b : ι → List σ} {x y : ι → ℝ}
  {a K d : ℝ}

def Checked (k : σ → ℝ) (b : ι → List σ) (y : ι → ℝ) (a : ℝ) :=
  ∀ i, ∀ t ∈ b i, y i ≠ 1 → scale (k t) * moment (arg k t (blend a (y i))) ≤ beta a

/-- Full interval feasibility, conservative value improvement and, when the
AMTD maximum is attained, a bound against the whole exact physical domain. -/
structure Guarantee (H k p : σ → ℝ) (b : ι → List σ) (x y : ι → ℝ) (a : ℝ) : Prop where
  path : ∀ c, 0 ≤ c → c ≤ 1 →
    Strict H (am k) b x (move c y) ∧ Strict H (lm k) b x (move c y)
  feasible : Strict H (lm k) b x (move a y)
  nominal : power H (lm k) p b x (fun _ => 1) = power H (am k) p b x (fun _ => 1)
  improvement :
    a * (power H (am k) p b x y - power H (lm k) p b x (fun _ => 1)) ≤
      power H (lm k) p b x (move a y) - power H (lm k) p b x (fun _ => 1)
  optimum : MaxAM H k p b x y →
    sSup (attainable H (lm k) p b x) ≤ power H (am k) p b x y ∧
    a * (sSup (attainable H (lm k) p b x) - power H (lm k) p b x (fun _ => 1)) ≤
      power H (lm k) p b x (move a y) - power H (lm k) p b x (fun _ => 1)

theorem exact_proposal (h : Design H k p b x y) (ha : 0 < a) (hb : a < 1)
    (hc : Checked k b y a) : Proposal H (am k) (lm k) p b x y a :=
  ⟨h.positive, h.prices, fun i t ht => lm_nominal (h.capacity i t ht),
    h.initial, h.final.toFeasible, fun i t ht => am_falling (h.capacity i t ht),
    ha, hb, fun i t ht => chord_of_threshold (h.capacity i t ht) ha hb
      (h.final.pos i) (hc i t ht), (path_strict h ha.le hb.le).2.heat⟩

theorem exact_support (h : Design H k p b x y) (v : ι → ℝ) (hv : Feasible H (lm k) b x v) :
    ∀ i, ∀ t ∈ b i, Support (am k) (lm k) (amD k) (y i) (v i) t := by
  intro i t ht
  have hk := h.capacity i t ht
  exact am_support hk (h.final.pos i) (hv.pos i) (fraction_le_one (h.final.heat i) t ht)
    (lm_le_am hk (hv.pos i))

theorem exact_upper [Nonempty ι] (h : Design H k p b x y) (hy : MaxAM H k p b x y)
    (v : ι → ℝ) (hv : Feasible H (lm k) b x v) :
    power H (lm k) p b x v ≤ power H (am k) p b x y := by
  obtain ⟨_, hg⟩ := stationary h hy
  exact network_upper h.positive h.prices h.final.toFeasible hv
    (fun i t ht => am_falling (h.capacity i t ht)) (exact_support h v hv) hg

theorem checked_guarantee [Nonempty ι] (h : Design H k p b x y)
    (ha : 0 < a) (hb : a < 1) (hc : Checked k b y a) : Guarantee H k p b x y a := by
  have hp := exact_proposal h ha hb hc
  refine ⟨fun _ => path_strict h, (path_strict h ha.le hb.le).2, common_power hp,
    network_chord hp, ?_⟩
  intro hy
  obtain ⟨_, hg⟩ := stationary h hy
  exact (network_guarantee hp (exact_support h) hg).2

theorem rational_guarantee [Nonempty ι] (h : Design H k p b x y) (hr : Safe K d a)
    (hk : ∀ i, ∀ t ∈ b i, k t ≤ K) (hd : ∀ i, ∀ t ∈ b i, arg k t (y i) ≤ d) :
    Guarantee H k p b x y a := by
  apply checked_guarantee h hr.lower hr.upper
  exact fun i t ht _ => safe_threshold hr (h.capacity i t ht) (hk i t ht) (h.final.pos i) (hd i t ht)

/-- No user-specified band. Both capacity and terminal-gap bounds are used. -/
theorem default_guarantee [Nonempty ι] (h : Design H k p b x y) (hK : 0 < K)
    (hk : ∀ i, ∀ t ∈ b i, k t ≤ K) :
    Guarantee H k p b x y (direct K (min 2 K)) := by
  apply rational_guarantee h (direct_safe (lt_min (by norm_num) hK) (min_le_left _ _)
    (min_le_right _ _)) hk
  intro i t ht
  have ht' := h.capacity i t ht
  exact le_min ((am_hot_iff ht' (h.final.pos i)).mp (h.final.hot i t ht)).le
    ((arg_lt_k ht' (h.final.pos i)).le.trans (hk i t ht))

end Adjust
end
