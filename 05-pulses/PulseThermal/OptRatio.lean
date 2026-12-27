import PulseThermal.Optimization

/-! Two limiting calibration fractions. The maximum of the chord-deficit
ratio starts at the right of any interior interval, and ends at the left. -/

noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Timing

variable {d p x y : ℝ}

def gap (d p c x : ℝ) := c * (x^p - x) - (1 + (d-1)*x - kernel d x)

theorem denom (hp : p < 1) (hx : x ∈ OpenUnit) : 0 < x^p - x :=
  sub_pos.mpr (Real.self_lt_rpow_of_lt_one hx.1 hx.2 hp)

theorem gap_eq (hp : p < 1) (hx : x ∈ OpenUnit) (c : ℝ) :
    gap d p c x = (c - ratio p d x) * (x^p - x) := by
  rw [sub_mul, ratio, div_mul_cancel₀ _ (denom hp hx).ne']
  rfl

theorem gap_nonneg (hp : p < 1) (hx : x ∈ OpenUnit) {c : ℝ} :
    0 ≤ gap d p c x ↔ ratio p d x ≤ c := by
  rw [gap_eq hp hx]
  exact (mul_nonneg_iff_of_pos_right (denom hp hx)).trans sub_nonneg

theorem kernel_convex (hd : d ∈ OpenUnit) : StrictConvexOn ℝ UnitSeg (kernel d) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) (continuous_kernel hd.1).continuousOn
  rw [interior_Icc]
  intro a ha b hb hab
  rw [(kernel_deriv d ha).deriv, (kernel_deriv d hb).deriv]
  exact slopeK_mono hd ha hb hab

theorem deficit_pos (hd : d ∈ OpenUnit) (hx : x ∈ OpenUnit) :
    0 < 1 + (d-1)*x - kernel d x := by
  have h := (kernel_convex hd).slope_strict_mono_adjacent
    (x := (0:ℝ)) (z := (1:ℝ)) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ hx.1 hx.2
  rw [kernel_zero hd.1, kernel_one, sub_zero,
    div_lt_div_iff₀ hx.1 (sub_pos.mpr hx.2)] at h
  linarith only [h]

theorem ratio_zero_mono (hd : d ∈ OpenUnit) : StrictMonoOn (ratio 0 d) OpenUnit := by
  intro a ha b hb hab
  have h := (kernel_convex hd).slope_strict_mono_adjacent
    (Ioo_subset_Icc_self ha) (z := (1:ℝ)) ⟨zero_le_one,le_rfl⟩ hab hb.2
  rw [kernel_one, div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hb.2)] at h
  rw [ratio,ratio,Real.rpow_zero,Real.rpow_zero,
    div_lt_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
  linarith only [h]

theorem gap_at_d (d : ℝ) (hx : x ∈ OpenUnit) :
    gap d d 1 x = x * (kernel d x - d) := by
  have he : kernel d x * (1-x) = 1-x^d := by
    rw [kernel_formula d hx.2.ne, div_mul_cancel₀ _ (sub_pos.mpr hx.2).ne']
  unfold gap
  linarith only [he]

theorem ratio_range (hd : d ∈ OpenUnit) (hp : p ≤ d) (hx : x ∈ OpenUnit) :
    ratio p d x ∈ OpenUnit := by
  have hk := kernel_anti hd (Ioo_subset_Icc_self hx)
    (b := (1:ℝ)) ⟨zero_le_one,le_rfl⟩ hx.2
  rw [kernel_one] at hk
  have h : 0 < gap d d 1 x := by rw [gap_at_d d hx]; exact mul_pos hx.1 (sub_pos.mpr hk)
  have hp1 := hp.trans_lt hd.2
  refine ⟨div_pos (deficit_pos hd hx) (denom hp1 hx), (div_lt_one (denom hp1 hx)).mpr ?_⟩
  unfold gap at h
  linarith only [h,Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hp]

theorem ratio_d_anti (hd : d ∈ OpenUnit) : StrictAntiOn (ratio d d) OpenUnit := by
  intro a ha b hb hab
  let f (u : ℝ) := u^(1-d)
  let g (u : ℝ) := 1 - f u * (kernel d u - d) / (1-f u)
  have hf : Continuous f := Real.continuous_rpow_const (sub_nonneg.mpr hd.2.le)
  have hz : f 0 = 0 := Real.zero_rpow (sub_pos.mpr hd.2).ne'
  have hg : ContinuousAt g 0 := continuousAt_const.sub
    ((hf.continuousAt.mul ((continuous_kernel hd.1).continuousAt.sub continuousAt_const)).div
      (continuousAt_const.sub hf.continuousAt) (by rw [hz]; norm_num))
  have hl : ratio d d a < g 0 := by
    simpa [g,hz] using (ratio_range hd le_rfl ha).2
  have hv : ∀ᶠ u in 𝓝[>] (0:ℝ), ratio d d a < g u :=
    hg.continuousWithinAt.tendsto.eventually_const_lt hl
  have hi : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 a := Ioo_mem_nhdsGT ha.1
  obtain ⟨u,hu,he⟩ := (hi.and hv).exists
  have ht : u ∈ OpenUnit := ⟨hu.1,hu.2.trans ha.2⟩
  have heq : g u = ratio d d u := by
    have hq : u^d * f u = u := by
      unfold f
      rw [← Real.rpow_add hu.1, add_sub_cancel, Real.rpow_one]
    have h : (1 - ratio d d u) * (u^d-u) = u * (kernel d u-d) := by
      rw [← gap_eq hd.2 ht, gap_at_d d ht]
    have hf' : 0 < 1-f u := sub_pos.mpr (Real.rpow_lt_one hu.1.le ht.2 (sub_pos.mpr hd.2))
    unfold g
    suffices h2 : f u * (kernel d u - d) / (1-f u) = 1-ratio d d u by linarith only [h2]
    rw [div_eq_iff hf'.ne']
    apply mul_left_cancel₀ (Real.rpow_pos_of_pos hu.1 d).ne'
    linear_combination -h + (kernel d u - d + (1 - ratio d d u)) * hq
  rw [heq] at he
  rcases min_lt_iff.mp (ratio_no_valley hd hd hu.1 hu.2 hab hb.2) with h | h
  · exact False.elim (not_lt_of_ge he.le h)
  · exact h

theorem gap_small (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) {c : ℝ}
    (hc : c ≤ 1) {x : ℝ} (hx : x ∈ UnitSeg) :
    gap d p c x ≤ x^p - x := by
  rcases hx.1.eq_or_lt with h|h
  · rw [← h]
    simp [gap,Real.zero_rpow hp.1.ne',kernel_zero hd.1]
  rcases hx.2.eq_or_lt with k|k
  · rw [k]
    simp [gap]
  have hs := mul_le_of_le_one_left (denom hp.2 ⟨h,k⟩).le hc
  exact (sub_le_self _ (deficit_pos hd ⟨h,k⟩).le).trans hs

end PulseThermal.Timing
