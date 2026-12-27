import PulseThermal.OptRatio

/-! A uniform strictly positive lower scale, obtained without any
discretization hypothesis. Only the three test points are used here. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Timing
variable {d p c : ℝ}

theorem gap_cont {α : Type*} [TopologicalSpace α] {P C X : α → ℝ} (hd : d ∈ OpenUnit)
    (hP : Continuous P) (hC : Continuous C) (hX : Continuous X)
    (h : ∀ z, X z ≠ 0 ∨ 0 < P z) :
    Continuous (fun z => gap d (P z) (C z) (X z)) :=
  (hC.mul ((hX.rpow hP h).sub hX)).sub
    ((continuous_const.add (continuous_const.mul hX)).sub ((continuous_kernel hd.1).comp hX))

theorem ratio_cont {α : Type*} [TopologicalSpace α] {P X : α → ℝ} (hd : d ∈ OpenUnit)
    (hP : Continuous P) (hX : Continuous X) (hp : ∀ z, P z < 1)
    (hx : ∀ z, X z ∈ OpenUnit) : Continuous (fun z => ratio (P z) d (X z)) :=
  ((continuous_const.add (continuous_const.mul hX)).sub ((continuous_kernel hd.1).comp hX)).div
    ((hX.rpow hP (fun z => Or.inl (hx z).1.ne')).sub hX) (fun z => (denom (hp z) (hx z)).ne')

def three (d : ℝ) (z : ℝ × ℝ) :=
  max |gap d z.1 z.2 (1/4)| (max |gap d z.1 z.2 (1/2)| |gap d z.1 z.2 (3/4)|)

theorem three_pos (hd : d ∈ OpenUnit) (hp : p ∈ Icc 0 d) (c : ℝ) :
    0 < three d (p,c) := by
  have hp1 := hp.2.trans_lt hd.2
  by_contra! h
  simp only [three,max_le_iff,abs_nonpos_iff] at h
  have he {x : ℝ} (hx : x ∈ OpenUnit) (hg : gap d p c x = 0) : ratio p d x = c := by
    rw [gap_eq hp1 hx,mul_eq_zero] at hg
    exact (sub_eq_zero.mp (hg.resolve_right (denom hp1 hx).ne')).symm
  have h1 := he (x := 1/4) (by constructor <;> norm_num) h.1
  have h2 := he (x := 1/2) (by constructor <;> norm_num) h.2.1
  have h3 := he (x := 3/4) (by constructor <;> norm_num) h.2.2
  rcases hp.1.eq_or_lt with h0|h0
  · subst p
    exact (ratio_zero_mono hd (a := 1/4) (b := 1/2) (by constructor <;> norm_num)
      (by constructor <;> norm_num) (by norm_num)).ne (h1.trans h2.symm)
  · have hs := ratio_no_valley (a := 1/4) (b := 1/2) (c := 3/4) (p := p)
      ⟨h0,hp1⟩ hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [h1,h2,h3,min_self] at hs
    exact lt_irrefl _ hs

theorem positive_scale (hd : d ∈ OpenUnit) :
    ∃ ε > 0, ∀ p ∈ Icc 0 d, ∀ c ∈ UnitSeg, ∀ x : ℝ,
      (∀ y ∈ Icc (1/4:ℝ) (3/4), 0 ≤ gap d p c y) →
      (∀ y ∈ UnitSeg, gap d p c y ≤ gap d p c x) → ε ≤ gap d p c x := by
  have h (x : ℝ) (hx : x ≠ 0) : Continuous (fun z : ℝ × ℝ => |gap d z.1 z.2 x|) :=
    (gap_cont hd continuous_fst continuous_snd continuous_const (fun _ => Or.inl hx)).abs
  have hct : Continuous (three d) :=
    (h (1/4) (by norm_num)).max ((h (1/2) (by norm_num)).max (h (3/4) (by norm_num)))
  have hk : IsCompact (Icc 0 d ×ˢ UnitSeg) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn
    ⟨(0,0),⟨le_rfl,hd.1.le⟩,⟨le_rfl,zero_le_one⟩⟩ hct.continuousOn
  refine ⟨three d z,three_pos hd hz.1 z.2,?_⟩
  intro p hp c hc x hlo hhi
  refine le_trans (hm (show (p,c) ∈ Icc 0 d ×ˢ UnitSeg from ⟨hp,hc⟩)) ?_
  have hs (y : ℝ) (hy : y ∈ Icc (1/4:ℝ) (3/4)) : |gap d p c y| ≤ gap d p c x := by
    rw [abs_of_nonneg (hlo y hy)]
    exact hhi y ⟨(show (0:ℝ) ≤ 1/4 by norm_num).trans hy.1,
      hy.2.trans (show (3:ℝ)/4 ≤ 1 by norm_num)⟩
  exact max_le (hs _ (by constructor <;> norm_num))
    (max_le (hs _ (by constructor <;> norm_num)) (hs _ (by constructor <;> norm_num)))

/-- For a sufficiently small positive calibration exponent, the pivot
lies to the right of u, in any interval containing u and v. -/
theorem early_fraction (hd : d ∈ OpenUnit) {u v : ℝ} (hu : u ∈ OpenUnit)
    (hv : v ∈ OpenUnit) (huv : u < v) :
    ∃ k ∈ Ioo 0 d, ratio k d u < ratio k d v := by
  have ht {x : ℝ} (hx : x ∈ OpenUnit) :
      ContinuousWithinAt (fun p => ratio p d x) (Ioi 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div
      ((continuousAt_const.rpow continuousAt_id (Or.inl hx.1.ne')).sub continuousAt_const)
      (denom zero_lt_one hx).ne'
  have hf : ∀ᶠ k in 𝓝[>] (0:ℝ), ratio k d u < ratio k d v :=
    (ht hu).tendsto.eventually_lt (ht hv).tendsto (ratio_zero_mono hd hu hv huv)
  have hi : ∀ᶠ k in 𝓝[>] (0:ℝ), k ∈ Ioo 0 d := Ioo_mem_nhdsGT hd.1
  exact (hi.and hf).exists

theorem small_site {k ε : ℝ} (hk : 0 < k) (he : 0 < ε) :
    ∃ a ∈ Ioo (0:ℝ) (1/4), a^k < ε := by
  have h : ContinuousWithinAt (fun a : ℝ => a^k) (Ioi 0) 0 :=
    (Real.continuous_rpow_const hk.le).continuousAt.continuousWithinAt
  have hf : ∀ᶠ a in 𝓝[>] (0:ℝ), a^k < ε := h.tendsto.eventually_lt_const
    (by simpa [Real.zero_rpow hk.ne'] using he)
  have hi : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo (0:ℝ) (1/4) := Ioo_mem_nhdsGT (by norm_num)
  exact (hi.and hf).exists

end PulseThermal.Timing
