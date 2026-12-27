import PulseThermal.AllDuty

/-! Sharpness for finite, strictly positive time constants. An affine
contraction preserves the mean. A vanishing admixture of a second physical
law restores the fractional moment exactly. -/

noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal

theorem power_concave {p : ℝ} (hp : p ∈ OpenUnit) :
    ConcaveOn ℝ UnitSeg (fun x : ℝ => x ^ p) := by
  apply StrictConcaveOn.concaveOn
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) (Real.continuous_rpow_const hp.1.le).continuousOn
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(power_deriv p hx).deriv, (power_deriv p hy).deriv]
  exact slopeP_anti hp hx hy hxy

theorem blend_inside {a m t : ℝ} (ha : a ∈ UnitSeg) (hm : m ∈ OpenUnit) (ht : t ∈ OpenUnit) :
    blend t a m ∈ OpenUnit := by
  have h1 := mul_nonneg (sub_nonneg.mpr ht.2.le) ha.1
  have h2 := mul_pos ht.1 hm.1
  constructor
  · exact add_pos_of_nonneg_of_pos h1 h2
  · unfold blend
    linarith only [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr ht.2.le),
      mul_lt_mul_of_pos_left hm.2 ht.1]

namespace Law
def shrink (μ : Law) {m t : ℝ} (hm : m ∈ OpenUnit) (ht : t ∈ OpenUnit) : Law where
  n := μ.n
  x i := blend t (μ.x i) m
  w := μ.w
  support i := Ioo_subset_Icc_self (blend_inside (μ.support i) hm ht)
  positive := μ.positive
  mass := μ.mass

def moving (μ : Law) (m : ℝ) (f : ℝ → ℝ) (t : ℝ) := μ.avg (fun x => f (blend t x m))

theorem shrink_physical (μ : Law) {m t : ℝ} (hm : m ∈ OpenUnit) (ht : t ∈ OpenUnit) :
    (μ.shrink hm ht).Physical := fun i => blend_inside (μ.support i) hm ht

theorem shrink_mean (μ : Law) {m t : ℝ} (hm : m ∈ OpenUnit) (ht : t ∈ OpenUnit)
    (he : μ.mean = m) : (μ.shrink hm ht).mean = m := by
  change μ.avg (fun x => (1 - t) * x + t * m) = m
  rw [avg_add, avg_scale, avg_const]
  change (1 - t) * μ.mean + t * m = m
  rw [he]
  ring

theorem moving_cont (μ : Law) (m : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (μ.moving m f) := by
  unfold moving avg blend
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (hf.comp
    (((continuous_const.sub continuous_id').mul continuous_const).add
      (continuous_id'.mul continuous_const)))

@[simp] theorem moving_zero (μ : Law) (m : ℝ) (f : ℝ → ℝ) : μ.moving m f 0 = μ.avg f := by
  simp [moving, blend]

theorem moving_moment {μ : Law} {p m n t : ℝ} (hp : p ∈ OpenUnit)
    (h : Feasible p m n) (hn : μ.moment p = n) (ht : t ∈ OpenUnit) :
    n ≤ μ.moving m (fun x => x ^ p) t := by
  have hs : n ≤ (1 - t) * n + t * (m ^ p) := by
    linarith only [mul_le_mul_of_nonneg_left h.upper ht.1.le]
  refine hs.trans ?_
  have ha : μ.avg (fun x => (1 - t) * x ^ p + t * m ^ p) = (1 - t) * n + t * m ^ p := by
    rw [avg_add, avg_scale, avg_const]
    change (1 - t) * μ.moment p + t * m ^ p = _
    rw [hn]
  rw [← ha]
  apply μ.avg_mono
  intro x hx
  exact (power_concave hp).2 hx (Ioo_subset_Icc_self h.hm) (sub_nonneg.mpr ht.2.le)
    ht.1.le (sub_add_cancel 1 t)
end Law

theorem physical_below {p m n : ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n) :
    ∃ η : Law, η.Physical ∧ η.mean = m ∧ η.moment p < n := by
  let μ := Law.pair (a := 0) (b := 1) (w := m) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ (Ioo_subset_Icc_self h.hm)
  have he : μ.mean = m := by rw [Law.mean, Law.pair_avg]; simp
  have hz : μ.moving m (fun x => x ^ p) 0 < n := by
    rw [Law.moving_zero, Law.pair_avg]
    simpa only [Real.zero_rpow hp.1.ne', Real.one_rpow, mul_zero, zero_add, mul_one] using h.lower
  have hct : ContinuousWithinAt (μ.moving m (fun x => x ^ p)) (Ioi 0) 0 :=
    (μ.moving_cont m (Real.continuous_rpow_const hp.1.le)).continuousAt.continuousWithinAt
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ.moving m (fun x => x ^ p) t < n :=
    hct.tendsto.eventually_lt_const hz
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ OpenUnit := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, he'⟩ := (Filter.Eventually.and hi hev).exists
  exact ⟨μ.shrink h.hm ht, μ.shrink_physical h.hm ht, μ.shrink_mean h.hm ht he, he'⟩

theorem physical_approx {p m n : ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n)
    (μ : Law) (hf : Fits μ p m n) {f : ℝ → ℝ} (hc : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Law, ν.Physical ∧ Fits ν p m n ∧ |ν.avg f - μ.avg f| < ε := by
  obtain ⟨η, hη, hηm, hηn⟩ := physical_below hp h
  let b := μ.moving m (fun x => x ^ p)
  let c (t : ℝ) := (b t - n) / (b t - η.moment p)
  let F (t : ℝ) := blend (c t) (μ.moving m f t) (η.avg f)
  have hb : b 0 = n := (μ.moving_zero m _).trans hf.2
  have h0 : c 0 = 0 := by simp [c, hb]
  have hbase : F 0 = μ.avg f := by simp [F, blend, h0]
  have hbc : ContinuousAt b 0 := (μ.moving_cont m (Real.continuous_rpow_const hp.1.le)).continuousAt
  have hcc : ContinuousAt c 0 :=
    (hbc.sub continuousAt_const).div (hbc.sub continuousAt_const)
      (sub_ne_zero.mpr (hb.symm ▸ hηn.ne' : b 0 ≠ η.moment p))
  have hfc : ContinuousAt F 0 :=
    ((continuousAt_const.sub hcc).mul (μ.moving_cont m hc).continuousAt).add
      (hcc.mul continuousAt_const)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |F t - μ.avg f| < ε := by
    have hlim : Tendsto (fun t => |F t - μ.avg f|) (𝓝[>] (0 : ℝ)) (𝓝 |F 0 - μ.avg f|) :=
      (hfc.sub continuousAt_const).abs.continuousWithinAt
    exact hlim.eventually_lt_const (by simpa [hbase] using hε)
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ OpenUnit := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, he'⟩ := (Filter.Eventually.and hi hev).exists
  have hbt : n ≤ b t := Law.moving_moment hp h hf.2 ht
  have hden := sub_pos.mpr (hηn.trans_le hbt)
  have hw : c t ∈ UnitSeg := ⟨div_nonneg (sub_nonneg.mpr hbt) hden.le,
    (div_le_one hden).mpr (sub_le_sub_left hηn.le _)⟩
  let ρ := μ.shrink h.hm ht
  refine ⟨ρ.mix η hw, Law.mix_physical (μ.shrink_physical h.hm ht) hη hw, ⟨?_, ?_⟩, ?_⟩
  · rw [Law.mean, Law.mix_avg]
    change blend (c t) ρ.mean η.mean = m
    rw [show ρ.mean = m from μ.shrink_mean h.hm ht hf.1, hηm, blend_self]
  · rw [Law.moment, Law.mix_avg]
    change blend (c t) (b t) (η.moment p) = n
    have he : c t * (b t - η.moment p) = b t - n := div_mul_cancel₀ _ hden.ne'
    unfold blend
    linarith only [he]
  · rw [Law.mix_avg]
    exact he'

/-- Neither endpoint of the all-duty interval can be improved even if
every relaxation time must be strictly positive and finite. -/
theorem physical_sharp {p m n d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (h : Feasible p m n) :
    ∃ lo hi : Law, Fits lo p m n ∧ Fits hi p m n ∧ EndTriple lo ∧ TwoNodes hi ∧
      (∀ μ : Law, Fits μ p m n → lo.peak d ≤ μ.peak d ∧ μ.peak d ≤ hi.peak d) ∧
      ∀ ε : ℝ, 0 < ε → ∃ l u : Law, l.Physical ∧ u.Physical ∧ Fits l p m n ∧ Fits u p m n ∧
        l.peak d < lo.peak d + ε ∧ hi.peak d - ε < u.peak d := by
  obtain ⟨a, b, ha, hb, h3, h2, hbd⟩ := all_duty hp hd h
  refine ⟨a, b, ha, hb, h3, h2, hbd, fun ε he => ?_⟩
  obtain ⟨l, hl, hlf, hle⟩ := physical_approx hp h a ha (continuous_kernel hd.1) he
  obtain ⟨u, hu, huf, hue⟩ := physical_approx hp h b hb (continuous_kernel hd.1) he
  refine ⟨l, u, hl, hu, hlf, huf, ?_, ?_⟩
  · unfold Law.peak
    linarith only [(abs_lt.mp hle).2]
  · unfold Law.peak
    linarith only [(abs_lt.mp hue).1]

end PulseThermal
