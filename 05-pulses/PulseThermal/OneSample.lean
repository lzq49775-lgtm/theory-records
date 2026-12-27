import PulseThermal.Feasible

/-! The one-sample reference envelope when the sampling time
coincides with the end of the pulse, for all duty fractions. -/

noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.OneSample

def F (d y : ℝ) := kernel d (y ^ d⁻¹)
def W (q y : ℝ) := q*y^(q-1) - (q-1)*y^q - 1
def V (q y : ℝ) := (q-1) - (q+1)*y + (q+1)*y^q - (q-1)*y^(q+1)
def S (q y : ℝ) := W q y / (1-y^q)^2

theorem derivW (q y : ℝ) (h : 0 < y) :
    HasDerivAt (W q) (q*(q-1)*y^(q-2)*(1-y)) y := by
  have r := Real.hasDerivAt_rpow_const (p := q-1) (Or.inl h.ne')
  have t := Real.hasDerivAt_rpow_const (p := q) (Or.inl h.ne')
  convert (((r.const_mul q).sub (t.const_mul (q-1))).sub_const 1) using 1
  rw [show q - 1 - 1 = q-2 by ring, show y^(q-1) = y^(q-2)*y by
    rw [← Real.rpow_add_one h.ne']; congr 1; ring]
  ring

theorem derivV (q y : ℝ) (h : 0 < y) :
    HasDerivAt (V q) ((q+1)*W q y) y := by
  have r := Real.hasDerivAt_rpow_const (p := q) (Or.inl h.ne')
  have t := Real.hasDerivAt_rpow_const (p := q+1) (Or.inl h.ne')
  have v := ((hasDerivAt_id' y).const_mul (q+1)).const_sub (q-1)
  convert ((v.add (r.const_mul (q+1))).sub (t.const_mul (q-1))) using 1
  unfold W
  rw [add_sub_cancel_right]
  ring

theorem Vpos {q y : ℝ} (hq : 1 < q) (hy : y ∈ OpenUnit) : 0 < V q y := by
  have hs (x : ℝ) (hx : x ∈ OpenUnit) : W q x < 0 := by
    refine (rightJet_of_deriv (derivW q)).neg_of_pos (by simp [W]) ?_ hx
    intro z hz
    exact mul_pos (mul_pos (mul_pos (zero_lt_one.trans hq) (sub_pos.mpr hq))
      (Real.rpow_pos_of_pos hz.1 _)) (sub_pos.mpr hz.2)
  refine (rightJet_of_deriv (derivV q)).pos_of_neg (by simp [V]) ?_ hy
  intro x hx
  exact mul_neg_of_pos_of_neg (by linarith) (hs x hx)

theorem derivF {d y : ℝ} (hd : d ∈ OpenUnit) (hy : y ∈ OpenUnit) :
    HasDerivAt (F d) (S d⁻¹ y) y := by
  have t := Real.hasDerivAt_rpow_const (p := d⁻¹) (Or.inl hy.1.ne')
  have h := ((hasDerivAt_id' y).const_sub 1).div (t.const_sub 1)
    (sub_ne_zero.mpr (Real.rpow_lt_one hy.1.le hy.2 (inv_pos.mpr hd.1)).ne')
  have hf : HasDerivAt (fun x : ℝ => (1-x)/(1-x^d⁻¹)) (S d⁻¹ y) y := by
    convert h using 1
    unfold S W
    congr 1
    rw [show y^d⁻¹ = y^(d⁻¹-1)*y by rw [← Real.rpow_add_one hy.1.ne',sub_add_cancel]]
    ring
  exact hf.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hy.1,gt_mem_nhds hy.2] with z h1 h2
    rw [F, kernel_formula d (Real.rpow_lt_one h1.le h2 (inv_pos.mpr hd.1)).ne,
      Real.rpow_inv_rpow h1.le hd.1.ne'])

theorem slope_mono {q : ℝ} (hq : 1 < q) : StrictMonoOn (S q) OpenUnit := by
  let D (x : ℝ) := q*x^(q-2)*V q x/(1-x^q)^3
  have h0 := zero_lt_one.trans hq
  have hb (x : ℝ) (hx : x ∈ OpenUnit) := sub_pos.mpr (Real.rpow_lt_one hx.1.le hx.2 h0)
  refine mono_from_deriv (g := D) ?_ (fun x hx =>
    div_pos (mul_pos (mul_pos h0 (Real.rpow_pos_of_pos hx.1 _)) (Vpos hq hx)) (pow_pos (hb _ hx) _))
  intro x hx
  have t := Real.hasDerivAt_rpow_const (p := q) (Or.inl hx.1.ne')
  convert (derivW q x hx.1).div ((t.const_sub 1).pow 2) (pow_ne_zero _ (hb x hx).ne') using 1
  simp only [D,V,W,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  have ht := hb x hx
  field_simp
  rw [Real.rpow_add_one hx.1.ne',
      show x^q = x^(q-1)*x by rw [← Real.rpow_add_one hx.1.ne',sub_add_cancel],
      show x^(q-1) = x^(q-2)*x by rw [← Real.rpow_add_one hx.1.ne']; congr 1; ring]
  ring

theorem secants {d a b c : ℝ} (hd : d ∈ OpenUnit) (ha : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hc : c ≤ 1) :
    (F d b-F d a)*(c-b) < (F d c-F d b)*(b-a) := by
  have ht : Continuous (F d) := (continuous_kernel hd.1).comp
    (Real.continuous_rpow_const (inv_nonneg.mpr hd.1.le))
  obtain ⟨x,hx,h1⟩ := mvt hab ht.continuousOn
    (fun _ hz => derivF hd ⟨ha.trans_lt hz.1,hz.2.trans (hbc.trans_le hc)⟩)
  obtain ⟨y,hy,h2⟩ := mvt hbc ht.continuousOn
    (fun _ hz => derivF hd ⟨(ha.trans_lt hab).trans hz.1,hz.2.trans_le hc⟩)
  have hs := slope_mono ((one_lt_inv₀ hd.1).mpr hd.2)
    ⟨ha.trans_lt hx.1,hx.2.trans (hbc.trans_le hc)⟩
    ⟨(ha.trans_lt hab).trans hy.1,hy.2.trans_le hc⟩ (hx.2.trans hy.1)
  rw [h1,h2]
  linarith only [mul_lt_mul_of_pos_right hs (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc))]

theorem tangent {d n y : ℝ} (hd : d ∈ OpenUnit) (hn : n ∈ OpenUnit) (hy : y ∈ UnitSeg) :
    F d n + S d⁻¹ n * (y-n) ≤ F d y := by
  have h : Continuous (F d) := (continuous_kernel hd.1).comp
    (Real.continuous_rpow_const (inv_nonneg.mpr hd.1.le))
  have hs := slope_mono ((one_lt_inv₀ hd.1).mpr hd.2)
  rcases lt_trichotomy y n with e|e|e
  · obtain ⟨x,hx,h1⟩ := mvt e h.continuousOn
      (fun _ hz => derivF hd ⟨hy.1.trans_lt hz.1,hz.2.trans hn.2⟩)
    have ht := hs ⟨hy.1.trans_lt hx.1,hx.2.trans hn.2⟩ hn hx.2
    linarith only [h1,mul_lt_mul_of_pos_right ht (sub_pos.mpr e)]
  · simp [e]
  · obtain ⟨x,hx,h1⟩ := mvt e h.continuousOn
      (fun _ hz => derivF hd ⟨hn.1.trans hz.1,hz.2.trans_le hy.2⟩)
    have ht := hs hn ⟨hn.1.trans hx.1,hx.2.trans_le hy.2⟩ hx.1
    linarith only [h1,mul_lt_mul_of_pos_right ht (sub_pos.mpr e)]

theorem line {d x : ℝ} (hd : d ∈ OpenUnit) (hx : x ∈ UnitSeg) :
    kernel d x ≤ d+(1-d)*(1-x^d) := by
  rcases hx.1.eq_or_lt with e | e
  · rw [← e, kernel_zero hd.1, Real.zero_rpow hd.1.ne']
    linarith
  rcases hx.2.eq_or_lt with h | h
  · simp [h]
  have ht := secants hd le_rfl (Real.rpow_pos_of_pos e d) (Real.rpow_lt_one hx.1 h hd.1) le_rfl
  unfold F at ht
  rw [Real.rpow_rpow_inv hx.1 hd.1.ne', Real.zero_rpow (inv_pos.mpr hd.1).ne',
    Real.one_rpow,kernel_zero hd.1,kernel_one] at ht
  linarith

theorem matched {d n : ℝ} (hd : d ∈ OpenUnit) (hn : n ∈ OpenUnit)
    (μ : Law) (hμ : μ.moment d = n) :
    (1-n)/(1-n^d⁻¹) ≤ μ.peak d ∧ μ.peak d ≤ d+(1-d)*μ.step d := by
  have h : ∀ x ∈ UnitSeg, F d n + S d⁻¹ n * (x^d-n) ≤ kernel d x := by
    intro x hx
    have ht := tangent hd hn (y := x^d)
      ⟨Real.rpow_nonneg hx.1 _,Real.rpow_le_one hx.1 hx.2 hd.1.le⟩
    have he : F d (x^d) = kernel d x := by rw [F,Real.rpow_rpow_inv hx.1 hd.1.ne']
    exact ht.trans_eq he
  have hl := μ.avg_mono h
  rw [Law.avg_add,Law.avg_const,Law.avg_scale,Law.avg_sub,Law.avg_const] at hl
  change F d n + S d⁻¹ n * (μ.moment d-n) ≤ μ.peak d at hl
  rw [hμ,sub_self,mul_zero,add_zero,F,kernel_formula d
    (Real.rpow_lt_one hn.1.le hn.2 (inv_pos.mpr hd.1)).ne,Real.rpow_inv_rpow hn.1.le hd.1.ne'] at hl
  have hu := μ.avg_mono (fun _ hx => line hd hx)
  rw [Law.avg_add,Law.avg_const,Law.avg_scale] at hu
  exact ⟨hl,hu⟩

theorem sharp {d n : ℝ} (hd : d ∈ OpenUnit) (hn : n ∈ OpenUnit) :
    ∃ μ ν : Law, μ.moment d = n ∧ ν.moment d = n ∧
      μ.peak d = (1-n)/(1-n^d⁻¹) ∧ ν.peak d = d+(1-d)*(1-n) := by
  have hx : n^d⁻¹ ∈ UnitSeg := ⟨Real.rpow_nonneg hn.1.le _,
    Real.rpow_le_one hn.1.le hn.2.le (inv_nonneg.mpr hd.1.le)⟩
  have h0 : (0:ℝ) ∈ UnitSeg := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ UnitSeg := ⟨zero_le_one,le_rfl⟩
  refine ⟨Law.pair hx hx h0,Law.pair h0 h1 (Ioo_subset_Icc_self hn),?_,?_,?_,?_⟩
  · rw [Law.moment,Law.pair_avg,Real.rpow_inv_rpow hn.1.le hd.1.ne']
    ring
  · rw [Law.moment,Law.pair_avg,Real.zero_rpow hd.1.ne',Real.one_rpow]
    ring
  · rw [Law.peak,Law.pair_avg,kernel_formula d
      (Real.rpow_lt_one hn.1.le hn.2 (inv_pos.mpr hd.1)).ne,Real.rpow_inv_rpow hn.1.le hd.1.ne']
    ring
  · rw [Law.peak,Law.pair_avg,kernel_zero hd.1,kernel_one]
    ring

def first (d x : ℝ) := d+(1-d)*(1-x^d)
def third (d x : ℝ) := d+(1-d)*(1-x^(1+d))+(1-x^d)-(1-x^(1:ℝ))

theorem excess {d x : ℝ} (hd : d ∈ OpenUnit) (hx : x ∈ UnitSeg) :
    third d x - kernel d x = x*(first d x - kernel d x) := by
  have he : (1-x)*kernel d x = 1-x^d := by
    by_cases h : x = 1
    · simp [h]
    rw [kernel_formula d h, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]
  unfold third first
  rw [Real.rpow_add' hx.1 (by linarith [hd.1] : 1+d ≠ 0),Real.rpow_one]
  linarith only [he]

theorem classical_chain {d : ℝ} (hd : d ∈ OpenUnit) (μ : Law) :
    μ.peak d ≤ d+(1-d)*μ.step (1+d)+μ.step d-μ.step 1 ∧
    d+(1-d)*μ.step (1+d)+μ.step d-μ.step 1 ≤ d+(1-d)*μ.step d := by
  have h (x : ℝ) (hx : x ∈ UnitSeg) : kernel d x ≤ third d x ∧ third d x ≤ first d x := by
    have e := excess hd hx
    have h0 : 0 ≤ first d x - kernel d x := sub_nonneg.mpr (line hd hx)
    constructor
    · exact sub_nonneg.mp ((mul_nonneg hx.1 h0).trans e.ge)
    · linarith only [e,mul_le_of_le_one_left h0 hx.2]
  have hl := μ.avg_mono (fun x hx => (h x hx).1)
  have hu := μ.avg_mono (fun x hx => (h x hx).2)
  unfold first at hu
  unfold third at hl hu
  rw [Law.avg_sub,Law.avg_add,Law.avg_add,Law.avg_const,Law.avg_scale] at hl hu
  rw [Law.avg_add,Law.avg_const,Law.avg_scale] at hu
  exact ⟨hl,hu⟩

end PulseThermal.OneSample
