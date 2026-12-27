import PulseThermal.Principal

/-! Existence of the principal pairs from the readings. The bounds are
nonvacuous for all finite physical spectra, including a single time scale. -/

noncomputable section
open Set
namespace PulseThermal

structure Feasible (p m n : ℝ) : Prop where
  hm : m ∈ OpenUnit
  lower : m < n
  upper : n ≤ m ^ p

theorem Law.avg_strict (μ : Law) {f g : ℝ → ℝ} (h : ∀ i, f (μ.x i) < g (μ.x i)) :
    μ.avg f < μ.avg g := by
  have hw : ∃ i, 0 < μ.w i := by
    by_contra! h0
    have z := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h0 i)
    rw [μ.mass] at z
    exact not_lt_of_ge z zero_lt_one
  obtain ⟨i, hi⟩ := hw
  exact Finset.sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left (h j).le (μ.positive j))
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩

theorem Law.mean_mem {μ : Law} (hμ : μ.Physical) : μ.mean ∈ OpenUnit := by
  constructor
  · simpa only [avg_const, mean] using
      (μ.avg_strict (f := fun _ => 0) (g := id) fun i => (hμ i).1)
  · simpa only [avg_const, mean] using
      (μ.avg_strict (f := id) (g := fun _ => 1) fun i => (hμ i).2)

theorem Law.feasible {p : ℝ} (hp : p ∈ OpenUnit) {μ : Law} (hμ : μ.Physical) :
    Feasible p μ.mean (μ.moment p) := by
  have hm := Law.mean_mem hμ
  refine ⟨hm, μ.avg_strict (fun i => Real.self_lt_rpow_of_lt_one (hμ i).1 (hμ i).2 hp.2), ?_⟩
  calc
    _ ≤ μ.avg (fun x => μ.mean ^ p + slopeP p μ.mean * (x - μ.mean)) := by
      apply μ.avg_mono
      intro x hx
      by_cases h : x = μ.mean
      · subst x
        simp
      exact (below_tangent hp hm hx h).le
    _ = _ := by
      rw [avg_add, avg_const, avg_scale, avg_sub, avg_const]
      change μ.mean ^ p + slopeP p μ.mean * (μ.mean - μ.mean) = _
      ring

/-- The interior point of the left representation is explicit. -/
def fastNode (p m n : ℝ) := (m / n) ^ (1 - p)⁻¹

theorem fastNode_spec {p m n : ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n) :
    fastNode p m n ∈ OpenUnit ∧ m ≤ fastNode p m n ∧
      fastNode p m n ^ (1 - p) = m / n := by
  have hm := h.hm.1
  have hn := hm.trans h.lower
  have hs := sub_pos.mpr hp.2
  have ht := div_pos hm hn
  have he : fastNode p m n ^ (1 - p) = m / n := Real.rpow_inv_rpow ht.le hs.ne'
  have ht0 : 0 < fastNode p m n := Real.rpow_pos_of_pos ht _
  refine ⟨⟨ht0, Real.rpow_lt_one ht.le ((div_lt_one hn).mpr h.lower) (inv_pos.mpr hs)⟩, ?_, he⟩
  rw [← Real.rpow_le_rpow_iff hm.le ht0.le hs, he, Real.rpow_sub hm, Real.rpow_one]
  exact div_le_div_of_nonneg_left hm.le hn h.upper

theorem left_exists {p m n : ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n) :
    ∃ a : PairRep p m n 0, a.t = fastNode p m n ∧ a.w = m / a.t := by
  obtain ⟨ht, hmt, he⟩ := fastNode_spec hp h
  let t := fastNode p m n
  have ht0 : 0 < t := ht.1
  have hn := h.hm.1.trans h.lower
  have hw : m / t ∈ UnitSeg := ⟨(div_pos h.hm.1 ht0).le, (div_le_one ht0).mpr hmt⟩
  have h1 : (1 - m / t) * 0 + m / t * t = m := by simp [ht0.ne']
  have h2 : (1 - m / t) * 0 ^ p + m / t * t ^ p = n := by
    rw [Real.zero_rpow hp.1.ne', mul_zero, zero_add]
    change t ^ (1 - p) = _ at he
    rw [Real.rpow_sub ht0, Real.rpow_one] at he
    have he' := (div_eq_div_iff (Real.rpow_pos_of_pos ht0 p).ne' hn.ne').mp he
    rw [div_mul_eq_mul_div, div_eq_iff ht0.ne']
    linarith
  exact ⟨⟨t, m / t, ht, hw, h1, h2⟩, rfl, rfl⟩

theorem right_exists {p m n : ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n) :
    ∃ b : PairRep p m n 1, kernel p b.t = (1 - n) / (1 - m) ∧ b.w = (1 - m) / (1 - b.t) := by
  have hm := sub_pos.mpr h.hm.2
  have hl : kernel p m ≤ (1 - n) / (1 - m) := by
    rw [kernel_formula p h.hm.2.ne]
    exact div_le_div_of_nonneg_right (sub_le_sub_left h.upper _) hm.le
  have hu : (1 - n) / (1 - m) < kernel p 0 := by
    rw [kernel_zero hp.1]
    exact (div_lt_one hm).mpr (sub_lt_sub_left h.lower _)
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' h.hm.1.le
    (continuous_kernel hp.1).continuousOn ⟨hl, hu.le⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun hz => by
    subst t
    exact hu.ne he.symm)
  have ht1 := ht.2.trans_lt h.hm.2
  have ht' := sub_pos.mpr ht1
  let w := (1 - m) / (1 - t)
  have hw : w ∈ UnitSeg := ⟨(div_pos hm ht').le, (div_le_one ht').mpr (sub_le_sub_left ht.2 _)⟩
  have hw1 : w * (1 - t) = 1 - m := div_mul_cancel₀ _ ht'.ne'
  have h1 : (1 - w) * 1 + w * t = m := by linarith only [hw1]
  have h2 : (1 - w) * 1 ^ p + w * t ^ p = n := by
    rw [Real.one_rpow]
    have he' := he
    rw [kernel_formula p ht1.ne] at he'
    have hr : w * (1 - t ^ p) = 1 - n := by
      unfold w
      rw [div_mul_eq_mul_div, div_eq_iff ht'.ne']
      linarith only [(div_eq_div_iff ht'.ne' hm.ne').mp he']
    linarith
  exact ⟨⟨t, w, ⟨ht0, ht1⟩, hw, h1, h2⟩, he, rfl⟩

/-- Two readings determine the SAME extremizing spectra for every duty
in each guaranteed band. The orientations of the bands are opposite. -/
theorem simultaneous_sharp {p m n : ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n) :
    ∃ fast slow : Law,
      fast.mean = m ∧ fast.moment p = n ∧ slow.mean = m ∧ slow.moment p = n ∧
      ∀ μ : Law, μ.mean = m → μ.moment p = n → ∀ d ∈ OpenUnit,
      (d ≤ p → slow.peak d ≤ μ.peak d ∧ μ.peak d ≤ fast.peak d) ∧
      (1 + 4 * p ≤ 3 * d → fast.peak d ≤ μ.peak d ∧ μ.peak d ≤ slow.peak d) := by
  obtain ⟨a, _, _⟩ := left_exists hp h
  obtain ⟨b, _, _⟩ := right_exists hp h
  obtain ⟨fast, hf1, hf2, hf⟩ := a.witness ⟨le_rfl, zero_le_one⟩
  obtain ⟨slow, hs1, hs2, hs⟩ := b.witness ⟨zero_le_one, le_rfl⟩
  refine ⟨fast, slow, hf1, hf2, hs1, hs2, ?_⟩
  intro μ hm hn d hd
  rw [hf, hs]
  exact ⟨fun hle => short_bounds hp hd hle a b μ hm hn, fun hle => long_bounds hp hd hle a b μ hm hn⟩

/-- Direct reading interface. -/
theorem two_readings {p : ℝ} (hp : p ∈ OpenUnit) (μ : Law) (hμ : μ.Physical) :
    ∃ fast slow : Law, fast.step 1 = μ.step 1 ∧ fast.step p = μ.step p ∧
      slow.step 1 = μ.step 1 ∧ slow.step p = μ.step p ∧
      ∀ ν : Law, ν.step 1 = μ.step 1 → ν.step p = μ.step p → ∀ d ∈ OpenUnit,
      (d ≤ p → slow.peak d ≤ ν.peak d ∧ ν.peak d ≤ fast.peak d) ∧
      (1 + 4 * p ≤ 3 * d → fast.peak d ≤ ν.peak d ∧ ν.peak d ≤ slow.peak d) := by
  obtain ⟨fast, slow, hf1, hf2, hs1, hs2, h⟩ := simultaneous_sharp hp (Law.feasible hp hμ)
  refine ⟨fast, slow, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Law.step_one, Law.step_one, hf1]
  · rw [Law.step_eq, Law.step_eq, hf2]
  · rw [Law.step_one, Law.step_one, hs1]
  · rw [Law.step_eq, Law.step_eq, hs2]
  intro ν h1 h2
  rw [Law.step_one, Law.step_one] at h1
  rw [Law.step_eq, Law.step_eq] at h2
  exact h ν (by linarith) (by linarith)

end PulseThermal
