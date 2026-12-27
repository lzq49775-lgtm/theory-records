import PulseThermal.TimingRange

/-! Bounding the gap between the Nth cold-start peak and the periodic
limit by two independently measurable late-step deficits. Both shifts are
optimal among comparisons with a fixed prefactor equal to the duty. -/

noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Warmup
variable {x d a : ℝ}

def g (d a x : ℝ) := x^a - x^(a+d) + d*x - d
def g1 (d a x : ℝ) := a*x^(a-1) - (a+d)*x^(a+d-1) + d
def g2 (d a x : ℝ) := x^(a-2)*(a*(a-1) - (a+d)*(a+d-1)*x^d)

theorem identity (d a : ℝ) (hx : x ∈ OpenUnit) :
    g d a x = (1-x)*(x^a * kernel d x - d) := by
  rw [g,kernel_formula d hx.2.ne,Real.rpow_add hx.1]
  have h := (sub_pos.mpr hx.2).ne'
  field_simp
  ring

theorem g_deriv (d a x : ℝ) (hx : 0 < x) : HasDerivAt (g d a) (g1 d a x) x := by
  have ha := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne')
  have hb := Real.hasDerivAt_rpow_const (p := a+d) (Or.inl hx.ne')
  convert (((ha.sub hb).add ((hasDerivAt_id' x).const_mul d)).sub_const d) using 1
  unfold g1
  ring

theorem g1_deriv (d a x : ℝ) (hx : 0 < x) : HasDerivAt (g1 d a) (g2 d a x) x := by
  have ha := Real.hasDerivAt_rpow_const (p := a-1) (Or.inl hx.ne')
  have hb := Real.hasDerivAt_rpow_const (p := a+d-1) (Or.inl hx.ne')
  convert (((ha.const_mul a).sub (hb.const_mul (a+d))).add_const d) using 1
  rw [show a-1-1=a-2 by ring,show a+d-1-1=a-2+d by ring,Real.rpow_add hx]
  unfold g2
  ring

theorem g_one (d a : ℝ) : g d a 1 = 0 := by simp [g]
theorem g1_one (d a : ℝ) : g1 d a 1 = 0 := by simp [g1]

theorem upper (hd : d ∈ OpenUnit) (hx : x ∈ OpenUnit) :
    x^((1-d)/2) * kernel d x < d := by
  let t := (1-d)/2
  have ht : t ∈ OpenUnit :=
    ⟨by unfold t; linarith only [hd.2],by unfold t; linarith only [hd.1]⟩
  have neg : ∀ y ∈ OpenUnit, g2 d t y < 0 := by
    intro y hy
    have he : (t+d)*(t+d-1) = t*(t-1) := by unfold t; ring
    rw [g2,he]
    apply mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy.1 _)
    have hlt := mul_lt_mul_of_neg_left (Real.rpow_lt_one hy.1.le hy.2 hd.1)
      (mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr ht.2))
    rw [mul_one] at hlt
    exact sub_neg.mpr hlt
  have hp : ∀ y ∈ OpenUnit, 0 < g1 d t y :=
    fun _ hy => (rightJet_of_deriv (g1_deriv d t)).pos_of_neg (g1_one d t) neg hy
  have hn := (rightJet_of_deriv (g_deriv d t)).neg_of_pos (g_one d t) hp hx
  rw [identity _ _ hx] at hn
  exact sub_neg.mp (neg_of_mul_neg_right hn (sub_nonneg.mpr hx.2.le))

theorem upper_iff (hd : d ∈ OpenUnit) :
    (∀ x ∈ OpenUnit, x^a * kernel d x ≤ d) ↔ (1-d)/2 ≤ a := by
  constructor
  · intro h
    by_contra! hn
    have hp : 0 < g2 d a 1 := by
      simp only [g2,Real.one_rpow,one_mul,mul_one]
      linarith only [mul_lt_mul_of_pos_left hn hd.1]
    have hc : ContinuousAt (g2 d a) 1 := by
      have h1 := (Real.hasDerivAt_rpow_const (p := a-2) (x := 1) (Or.inl one_ne_zero)).continuousAt
      have h2 := (Real.hasDerivAt_rpow_const (p := d) (x := 1) (Or.inl one_ne_zero)).continuousAt
      exact h1.mul (continuousAt_const.sub (continuousAt_const.mul h2))
    have he : ∀ᶠ y in 𝓝 (1:ℝ), 0 < g2 d a y := hc.tendsto.eventually_const_lt hp
    obtain ⟨b,hb,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (show {y | 0 < g2 d a y} ∈ 𝓝[<] (1:ℝ) from mem_nhdsWithin_of_mem_nhds he)
    have ht : ∀ y ∈ Ioo (max b 0) 1, 0 < g2 d a y :=
      fun _ hy => hh ⟨(le_max_left _ _).trans_lt hy.1,hy.2⟩
    have h1 := (rightJet_of_deriv (g1_deriv d a)).tail_neg (le_max_right b 0) (g1_one d a) ht
    have h0 := (rightJet_of_deriv (g_deriv d a)).tail_pos (le_max_right b 0) (g_one d a) h1
    have hm : max b (0:ℝ) < 1 := max_lt hb zero_lt_one
    obtain ⟨x,hx,hx1⟩ := exists_between hm
    have hx' : x ∈ OpenUnit := ⟨(le_max_right _ _).trans_lt hx,hx1⟩
    have hpos := h0 x ⟨hx,hx1⟩
    rw [identity _ _ hx'] at hpos
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1.le)
      (sub_nonpos.mpr (h x hx'))) hpos
  · intro h x hx
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le h)
      (kernel_bounds hd hx).1.le).trans (upper hd hx).le

theorem lower (hd : d ∈ OpenUnit) (hx : x ∈ OpenUnit) : d < kernel d x := by
  simpa only [kernel_one] using kernel_anti hd (Ioo_subset_Icc_self hx)
    (b := 1) ⟨zero_le_one,le_rfl⟩ hx.2

theorem lower_iff (hd : d ∈ OpenUnit) :
    (∀ x ∈ OpenUnit, d ≤ x^a * kernel d x) ↔ a ≤ 0 := by
  constructor
  · intro h
    by_contra! hn
    have hx : d^(a⁻¹) ∈ OpenUnit := ⟨Real.rpow_pos_of_pos hd.1 _,
      Real.rpow_lt_one hd.1.le hd.2 (inv_pos.mpr hn)⟩
    have h1 := h _ hx
    rw [Real.rpow_inv_rpow hd.1.le hn.ne'] at h1
    exact not_lt_of_ge h1 (mul_lt_of_lt_one_right hd.1 (kernel_bounds hd hx).2)
  · intro h x hx
    have hh := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le h
    rw [Real.rpow_zero] at hh
    exact (lower hd hx).le.trans (le_mul_of_one_le_left (kernel_bounds hd hx).1.le hh)

/-- A separate qualification step can bound the transient bias in a
periodic reference measurement, without fitting a time constant. -/
theorem transient (hd : d ∈ OpenUnit) (n : ℕ) (_hn : 0 < n) (μ : Law) (hμ : μ.Physical) :
    d*(1-μ.step n) ≤ μ.peak d - μ.avg (fun x => coldPeak x d n) ∧
    μ.peak d - μ.avg (fun x => coldPeak x d n) ≤ d*(1-μ.step ((n:ℝ)-(1-d)/2)) := by
  have hb (x : ℝ) (hx : x ∈ OpenUnit) :
      d*x^(n:ℝ) < kernel d x - coldPeak x d n ∧
      kernel d x - coldPeak x d n < d*x^((n:ℝ)-(1-d)/2) := by
    have hn : kernel d x - coldPeak x d n = kernel d x * x^(n:ℝ) := by
      rw [coldPeak_closed hx,Real.rpow_natCast]
      ring
    rw [hn]
    refine ⟨mul_lt_mul_of_pos_right (lower hd hx) (Real.rpow_pos_of_pos hx.1 _),?_⟩
    have hu := mul_lt_mul_of_pos_right (upper hd hx)
      (Real.rpow_pos_of_pos hx.1 ((n:ℝ)-(1-d)/2))
    rw [mul_comm (x^((1-d)/2)),mul_assoc,← Real.rpow_add hx.1,
      add_sub_cancel] at hu
    exact hu
  have hl := μ.avg_strict (f := fun x => d*x^(n:ℝ))
    (g := fun x => kernel d x - coldPeak x d n) (fun i => (hb _ (hμ i)).1)
  have hu := μ.avg_strict (f := fun x => kernel d x - coldPeak x d n)
    (g := fun x => d*x^((n:ℝ)-(1-d)/2)) (fun i => (hb _ (hμ i)).2)
  rw [Law.avg_scale,Law.avg_sub] at hl hu
  rw [Law.step_eq,Law.step_eq,sub_sub_cancel,sub_sub_cancel]
  exact ⟨hl.le,hu.le⟩

def residual (μ : Law) (d : ℝ) (n : ℕ) := μ.peak d - μ.avg (fun x => coldPeak x d n)
def allowance (μ : Law) (d : ℝ) (n : ℕ) := d*(1-μ.step ((n:ℝ)-(1-d)/2))

/-- The sufficient stopping test lags the actual tolerance crossing by
at most one pulse. No upper bound on the time constants is required. -/
theorem one_more (hd : d ∈ OpenUnit) (n : ℕ) (hn : 0 < n) (μ : Law) (hμ : μ.Physical) :
    allowance μ d (n+1) ≤ residual μ d n ∧ residual μ d n ≤ allowance μ d n := by
  have hb := transient hd n hn μ hμ
  refine ⟨le_trans ?_ hb.1,hb.2⟩
  unfold allowance
  rw [Law.step_eq,Law.step_eq,sub_sub_cancel,sub_sub_cancel]
  apply mul_le_mul_of_nonneg_left _ hd.1.le
  apply μ.avg_mono
  intro x hx
  rcases hx.1.eq_or_lt with hz|hz
  · have hp : (0:ℝ) < n := by exact_mod_cast hn
    have hq : (0:ℝ) < ((n+1:ℕ):ℝ) - (1-d)/2 := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hd.1,hp]
    rw [← hz,Real.zero_rpow hp.ne',Real.zero_rpow hq.ne']
  · apply Real.rpow_le_rpow_of_exponent_ge hz hx.2
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hd.1]

/-- Consecutive peaks can be arbitrarily close while the last peak still
misses an arbitrarily large fraction of the mean steady rise. -/
theorem small_increment (hd : d ∈ OpenUnit) (n : ℕ) {ε η : ℝ} (he : 0 < ε) (hη : η < d) :
    ∃ x ∈ OpenUnit, 0 < coldPeak x d (n+1) - coldPeak x d n ∧
      coldPeak x d (n+1) - coldPeak x d n < ε ∧ η < kernel d x - coldPeak x d (n+1) := by
  have hk := continuous_kernel hd.1
  have u : Continuous (fun x : ℝ => (x^n-x^(n+1))*kernel d x) := by fun_prop
  have v : Continuous (fun x : ℝ => x^(n+1)*kernel d x) := by fun_prop
  have h1 : ∀ᶠ x in 𝓝[<] (1:ℝ), (x^n-x^(n+1))*kernel d x < ε :=
    u.continuousWithinAt.tendsto.eventually_lt_const (by simpa using he)
  have h2 : ∀ᶠ x in 𝓝[<] (1:ℝ), η < x^(n+1)*kernel d x :=
    v.continuousWithinAt.tendsto.eventually_const_lt (by simpa using hη)
  have hs : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ OpenUnit := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨x,hx,ha,hb⟩ := (hs.and (h1.and h2)).exists
  have h0 : x^(n+1) < x^n := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hx.1 n) hx.2
  have hp := mul_pos (sub_pos.mpr h0) (kernel_bounds hd hx).1
  refine ⟨x,hx,?_⟩
  rw [coldPeak_closed hx,coldPeak_closed hx]
  constructor
  · linarith only [hp]
  · constructor <;> linarith only [ha,hb]

end PulseThermal.Warmup
