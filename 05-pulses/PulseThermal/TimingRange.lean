import PulseThermal.ExactTiming
import PulseThermal.Transition

/-! The optimal reading is strictly after two thirds of the on-time.
A scaled gap is smooth near the slow endpoint and has a double zero. -/

noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Timing

variable {d p c E x : ℝ}

def scaled (d p c x : ℝ) :=
  c*x^(p-1) - c*x^p - x^(d-1) + (c+d-1)*x + (2-c-d)
def scaled1 (d p c x : ℝ) :=
  c*((p-1)*x^(p-2)) - c*(p*x^(p-1)) - (d-1)*x^(d-2) + (c+d-1)
def scaled2 (d p c x : ℝ) :=
  x^(p-3) * (c*(1-p)*(2-p+p*x) - (1-d)*(2-d)*x^(d-p))

theorem scaled_eq (d p c : ℝ) (hx : x ∈ OpenUnit) :
    scaled d p c x = (1-x)/x * gap d p c x := by
  have h0 := hx.1.ne'
  have h1 := (sub_pos.mpr hx.2).ne'
  rw [scaled, gap, kernel_formula d hx.2.ne, Real.rpow_sub_one h0, Real.rpow_sub_one h0]
  field_simp
  ring

theorem scaled_deriv (d p c x : ℝ) (hx : 0 < x) :
    HasDerivAt (scaled d p c) (scaled1 d p c x) x := by
  have hp := Real.hasDerivAt_rpow_const (p := p-1) (Or.inl hx.ne')
  have hq := Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
  have hd := Real.hasDerivAt_rpow_const (p := d-1) (Or.inl hx.ne')
  convert ((((hp.const_mul c).sub (hq.const_mul c)).sub hd).add
    ((hasDerivAt_id' x).const_mul (c+d-1)) |>.add_const (2-c-d)) using 1
  rw [show p-1-1=p-2 by ring,show d-1-1=d-2 by ring]
  unfold scaled1
  ring

theorem scaled1_deriv (d p c x : ℝ) (hx : 0 < x) :
    HasDerivAt (scaled1 d p c) (scaled2 d p c x) x := by
  have hp := Real.hasDerivAt_rpow_const (p := p-2) (Or.inl hx.ne')
  have hq := Real.hasDerivAt_rpow_const (p := p-1) (Or.inl hx.ne')
  have hd := Real.hasDerivAt_rpow_const (p := d-2) (Or.inl hx.ne')
  convert ((((hp.const_mul (p-1)).const_mul c).sub ((hq.const_mul p).const_mul c)).sub
    (hd.const_mul (d-1)) |>.add_const (c+d-1)) using 1
  have he : x^(d-2-1) = x^(p-3)*x^(d-p) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [he,show p-2-1=p-3 by ring,show p-1-1=p-3+1 by ring,Real.rpow_add_one hx.ne']
  unfold scaled2
  ring

theorem scaled_one (d p c : ℝ) : scaled d p c 1 = 0 := by simp [scaled]; ring
theorem scaled1_one (d p c : ℝ) : scaled1 d p c 1 = 0 := by simp [scaled1]; ring

theorem slow_floor (h : Balanced d p c E) :
    (1-d)*(2-d) ≤ 2*c*(1-p) := by
  by_contra! hlt
  have hn : scaled2 d p c 1 < 0 := by
    simp only [scaled2,Real.one_rpow,mul_one,one_mul]
    linarith only [hlt]
  have hc : ContinuousAt (scaled2 d p c) 1 := by
    unfold scaled2
    have hp := (Real.hasDerivAt_rpow_const (p := p-3) (x := 1) (Or.inl one_ne_zero)).continuousAt
    have hd := (Real.hasDerivAt_rpow_const (p := d-p) (x := 1) (Or.inl one_ne_zero)).continuousAt
    exact hp.mul ((continuousAt_const.mul
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id))).sub
        (continuousAt_const.mul hd))
  have hnear : ∀ᶠ y in 𝓝 (1:ℝ), scaled2 d p c y < 0 := hc.tendsto.eventually_lt_const hn
  obtain ⟨a,ha,ha'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (show {y | scaled2 d p c y < 0} ∈ 𝓝[<] (1:ℝ) from mem_nhdsWithin_of_mem_nhds hnear)
  let b := max a 0
  have hb : b < 1 := max_lt ha zero_lt_one
  have hb0 : 0 ≤ b := le_max_right _ _
  have hf : ∀ y ∈ Ioo b 1, scaled2 d p c y < 0 :=
    fun y hy => ha' ⟨(le_max_left a 0).trans_lt hy.1,hy.2⟩
  have h1 := (rightJet_of_deriv (scaled1_deriv d p c)).tail_pos hb0 (scaled1_one d p c) hf
  have h0 := (rightJet_of_deriv (scaled_deriv d p c)).tail_neg hb0 (scaled_one d p c) h1
  obtain ⟨x,hx,hx1⟩ := exists_between hb
  have hx' : x ∈ OpenUnit := ⟨hb0.trans_lt hx,hx1⟩
  have hneg := h0 x ⟨hx,hx1⟩
  rw [scaled_eq d p c hx'] at hneg
  exact not_lt_of_ge (mul_nonneg (div_pos (sub_pos.mpr hx1) hx'.1).le
    (h.band x (Ioo_subset_Icc_self hx')).1) hneg

theorem late_enough (hd : d ∈ OpenUnit) (h : Balanced d p c E) : 2*d < 3*p := by
  by_contra! h0
  have hpos : ∀ x ∈ OpenUnit, 0 < scaled2 d p c x := by
    intro x hx
    have hd' : d-p ∈ OpenUnit :=
      ⟨sub_pos.mpr h.time.2,by linarith only [hd.2,h.time.1]⟩
    have hpow : x^(d-p) < 1 + (d-p)*(x-1) := by
      have hk := kernel_anti hd' (Ioo_subset_Icc_self hx) (b := 1) ⟨zero_le_one,le_rfl⟩ hx.2
      rw [kernel_one,kernel_formula _ hx.2.ne,lt_div_iff₀ (sub_pos.mpr hx.2)] at hk
      linarith only [hk]
    have hlin : 2*x^(d-p) < 2-p+p*x := by
      linarith only [hpow,mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hx.2.le)]
    have hpd : 0 < (1-d)*(2-d) := mul_pos (sub_pos.mpr hd.2) (by linarith only [hd.2])
    have hpp : 0 < 2-p+p*x := by linarith only [hlin,Real.rpow_pos_of_pos hx.1 (d-p)]
    refine mul_pos (Real.rpow_pos_of_pos hx.1 _) (sub_pos.mpr ?_)
    linarith only [mul_lt_mul_of_pos_left hlin hpd,mul_le_mul_of_nonneg_right (slow_floor h) hpp.le]
  have h1 : ∀ y ∈ OpenUnit, scaled1 d p c y < 0 := fun _ hy =>
    (rightJet_of_deriv (scaled1_deriv d p c)).neg_of_pos (scaled1_one d p c) hpos hy
  obtain ⟨l,t,r,hl,hlt,htr,hr,_,ht,_⟩ := h.contacts
  have hi : t ∈ OpenUnit := ⟨hl.trans hlt,htr.trans hr⟩
  have h2 := (rightJet_of_deriv (scaled_deriv d p c)).pos_of_neg (scaled_one d p c) h1 hi
  rw [scaled_eq d p c hi,ht,mul_zero] at h2
  exact lt_irrefl _ h2

theorem coefficient_sign (hd : d ∈ OpenUnit) (h : Balanced d p c E) : 0 < d-1+c := by
  have hp := h.time.2.trans hd.2
  have hk : d < 2*p := by linarith only [late_enough hd h,hd.1]
  have hn := mul_pos (sub_pos.mpr hd.2) (sub_pos.mpr hk)
  by_contra! hn'
  linarith only [hn,slow_floor h,mul_nonpos_of_nonpos_of_nonneg hn' (sub_nonneg.mpr hp.le)]

theorem optimal_window (hd : d ∈ OpenUnit) :
    ∃ p ∈ Ioo (2*d/3) d, ∃ c ∈ Ioo (1-d) 1, ∃ E > 0, Balanced d p c E ∧
      risk d p = E ∧ (∀ q ∈ OpenUnit, q ≠ p → E < risk d q) ∧
      ∀ μ : Law, |μ.peak d - rule d c E μ.mean (μ.moment p)| ≤ E := by
  obtain ⟨p,c,E,h⟩ := balanced_exists hd
  exact ⟨p,⟨by linarith only [late_enough hd h],h.time.2⟩,
    c,⟨by linarith only [coefficient_sign hd h],h.coeff.2⟩,E,h.positive,h,
    (sharp hd h).2.1,(sharp hd h).2.2,balanced_uniform h⟩

end PulseThermal.Timing
