import PulseThermal.Alternation

/-! The exact all-duty design theorem, on finite physical laws. The
infimum ranges over every function of the two calibrated readings. -/
noncomputable section
open Set
namespace PulseThermal.Timing

def attainable (d q : ℝ) : Set ℝ :=
  {b | ∃ f : ℝ → ℝ → ℝ, ∀ μ : Law, μ.Physical → |μ.peak d - f μ.mean (μ.moment q)| ≤ b}

def risk (d q : ℝ) := sInf (attainable d q)

variable {d p q c E B : ℝ}

theorem available (hd : d ∈ OpenUnit) (q : ℝ) : (attainable d q).Nonempty := by
  refine ⟨1,fun _ _ => 0,?_⟩
  intro μ _
  have hl : μ.avg (fun _ => d) ≤ μ.peak d := by
    apply μ.avg_mono
    intro x hx
    simpa only [kernel_one] using (kernel_anti hd).antitoneOn hx ⟨zero_le_one,le_rfl⟩ hx.2
  have hu : μ.peak d ≤ μ.avg (fun _ => 1) := by
    apply μ.avg_mono
    intro x hx
    simpa only [kernel_zero hd.1] using (kernel_anti hd).antitoneOn ⟨le_rfl,zero_le_one⟩ hx hx.1
  rw [Law.avg_const] at hl hu
  rw [sub_zero,abs_of_pos (hd.1.trans_le hl)]
  exact hu

/-- An estimator need not be continuous. Exact preservation of the two
readings lets a physical guarantee pass to a limiting law. -/
theorem compact_bound (hd : d ∈ OpenUnit) (hq : q ∈ OpenUnit)
    {μ ν : Law} (hν : ν.Physical) (hf : Fits μ q ν.mean (ν.moment q))
    {f : ℝ → ℝ → ℝ} (hB : ∀ ρ : Law, ρ.Physical → |ρ.peak d - f ρ.mean (ρ.moment q)| ≤ B) :
    |μ.peak d - f ν.mean (ν.moment q)| ≤ B := by
  by_contra! h
  obtain ⟨η,hη,hηf,hv⟩ := physical_approx hq (Law.feasible hq hν) μ hf
    (continuous_kernel hd.1) (sub_pos.mpr h)
  have he := hB η hη
  rw [hηf.1,hηf.2] at he
  change |η.peak d - μ.peak d| < _ at hv
  rw [abs_sub_comm] at hv
  linarith only [he,hv,abs_sub_le (μ.peak d) (η.peak d) (f ν.mean (ν.moment q))]

theorem separated (hd : d ∈ OpenUnit) (h : Balanced d p c E) (hq : q ∈ OpenUnit) :
    ∃ M, E ≤ M ∧ (q ≠ p → E < M) ∧ ∀ b ∈ attainable d q, M ≤ b := by
  obtain ⟨μ,ν,hν,hf,hle,hlt⟩ := obstruction hd h hq
  refine ⟨(ν.peak d - μ.peak d)/2,by linarith only [hle],fun hne => by
    linarith only [hlt hne],?_⟩
  rintro b ⟨f,hb⟩
  have hl := (abs_le.mp (compact_bound hd hq hν hf hb)).1
  have hu := (abs_le.mp (hb ν hν)).2
  linarith only [hl,hu]

theorem sharp (hd : d ∈ OpenUnit) (h : Balanced d p c E) :
    IsLeast (attainable d p) E ∧ risk d p = E ∧
    ∀ q ∈ OpenUnit, q ≠ p → E < risk d q := by
  have hp : p ∈ OpenUnit := ⟨h.time.1,h.time.2.trans hd.2⟩
  obtain ⟨M,hm,_,hlo⟩ := separated hd h hp
  have he : E ∈ attainable d p := ⟨rule d c E,fun μ _ => balanced_uniform h μ⟩
  have hl : IsLeast (attainable d p) E := ⟨he,fun _ hx => hm.trans (hlo _ hx)⟩
  refine ⟨hl,hl.csInf_eq,?_⟩
  intro q hq hne
  obtain ⟨N,_,hgt,hN⟩ := separated hd h hq
  exact (hgt hne).trans_le (le_csInf (available hd q) hN)

/-- Exact and unique minimax first time with terminal time fixed. -/
theorem exact_timing (hd : d ∈ OpenUnit) :
    ∃ p ∈ Ioo 0 d, ∃ c ∈ OpenUnit, ∃ E > 0, Balanced d p c E ∧
      (∀ μ : Law, |μ.peak d - rule d c E μ.mean (μ.moment p)| ≤ E) ∧
      risk d p = E ∧ ∀ q ∈ OpenUnit, q ≠ p → risk d p < risk d q := by
  obtain ⟨p,c,E,h⟩ := balanced_exists hd
  obtain ⟨_,he,hs⟩ := sharp hd h
  exact ⟨p,h.time,c,h.coeff,E,h.positive,h,balanced_uniform h,he,
    fun q hq hne => he.trans_lt (hs q hq hne)⟩

theorem unique_fraction (hd : d ∈ OpenUnit) :
    ∃! p, p ∈ OpenUnit ∧ ∀ q ∈ OpenUnit, risk d p ≤ risk d q := by
  obtain ⟨p,hp,_,_,_,_,_,_,_,h⟩ := exact_timing hd
  have hpu : p ∈ OpenUnit := ⟨hp.1,hp.2.trans hd.2⟩
  refine ⟨p,⟨hpu,?_⟩,?_⟩
  · intro q hq
    by_cases he : q = p
    · rw [he]
    exact (h q hq he).le
  · intro q hq
    exact by_contra fun hne => not_lt_of_ge (hq.2 p hpu) (h q hq.1 hne)

theorem unique_balance (hd : d ∈ OpenUnit) (h : Balanced d p c E) {c' E' : ℝ}
    (h' : Balanced d q c' E') : p = q ∧ c = c' ∧ E = E' := by
  have hp : p ∈ OpenUnit := ⟨h.time.1,h.time.2.trans hd.2⟩
  have hq : q ∈ OpenUnit := ⟨h'.time.1,h'.time.2.trans hd.2⟩
  have eq : p = q := by
    by_contra hn
    have he := (sharp hd h).2.2 q hq (Ne.symm hn)
    have hf := (sharp hd h').2.2 p hp hn
    rw [(sharp hd h').2.1] at he
    rw [(sharp hd h).2.1] at hf
    exact not_lt_of_ge he.le hf
  subst q
  have key {a b A B : ℝ} (h1 : Balanced d p a A) (h2 : Balanced d p b B) : a ≤ b := by
    obtain ⟨l,t,r,h0,h1',h2',h3,_,hz,_⟩ := h1.contacts
    have ht : t ∈ OpenUnit := ⟨h0.trans h1',h2'.trans h3⟩
    have hle := (gap_nonneg hp.2 ht).mp (h2.band t (Ioo_subset_Icc_self ht)).1
    rw [gap_eq hp.2 ht,mul_eq_zero] at hz
    exact (sub_eq_zero.mp (hz.resolve_right (denom hp.2 ht).ne')).le.trans hle
  exact ⟨rfl,le_antisymm (key h h') (key h' h), (sharp hd h).2.1.symm.trans (sharp hd h').2.1⟩

/-- Formula in the step readings, without requiring explicit moments. -/
theorem dimensional (h : Balanced d p c E) (μ : Law) {R X Y H : ℝ} (hr : 0 ≤ R)
    (hX : X = R*μ.step p) (hY : Y = R*μ.step 1) (hH : H = R*μ.peak d) :
    |H - ((d+E)*R + c*X - (d-1+c)*Y)| ≤ E*R := by
  have he : H - ((d+E)*R + c*X - (d-1+c)*Y) =
      (μ.peak d - rule d c E μ.mean (μ.moment p))*R := by
    rw [hX,hY,hH,Law.step_one,Law.step_eq,rule]
    ring
  rw [he,abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_right (balanced_uniform h μ) hr

end PulseThermal.Timing
