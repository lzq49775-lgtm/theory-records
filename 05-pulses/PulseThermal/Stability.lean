import PulseThermal.LocalDesign

/-! Exact local stability of the unique minimax first reading under
independent deterministic errors on both step ordinates. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Robust

namespace Sites
variable (s : Sites) {p q d c E u v : ℝ}

def value (e p q u v : ℝ) := s.F e (s.A p e u v) (s.B p e u v) q

theorem value_cont {α : Type*} [TopologicalSpace α] (e p q : ℝ) {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun w => s.value e p q (u w) (v w)) := by
  have ha := s.A_cont p e hu hv
  have hb := s.B_cont p e hu hv
  unfold value F blend
  fun_prop

def high (p q u v : ℝ) :=
  if q < p then s.value 0 p q u v else s.value 1 p q u v

def low (p q h u v : ℝ) :=
  if q < p then s.value 1 p q u v else s.value 0 p q (u+h*v) 0

theorem high_cont (p q v : ℝ) : Continuous (fun w => s.high p q w v) := by
  by_cases h : q < p
  · simp only [high,if_pos h]
    exact s.value_cont _ _ _ continuous_id' continuous_const
  · simp only [high,if_neg h]
    exact s.value_cont _ _ _ continuous_id' continuous_const

theorem low_cont (p q h v : ℝ) : Continuous (fun w => s.low p q h w v) := by
  by_cases hx : q < p
  · simp only [low,if_pos hx]
    exact s.value_cont _ _ _ continuous_id' continuous_const
  · simp only [low,if_neg hx]
    exact s.value_cont _ _ _ (continuous_id'.add continuous_const) continuous_const

variable {s}

theorem Contacts.strict_early (z : s.Contacts d p c E) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : s.Good p ((d-1+c)/c) u v) (hq : q ∈ OpenUnit) (hne : q ≠ p) :
    -2*u < s.high p q u v ∧ s.low p q ((d-1+c)/c) u v < 2*u := by
  have h := z.tests hu hv hw
  rcases lt_or_gt_of_ne hne with hl|hr
  · simp only [high,low,if_pos hl,value]
    exact ⟨h.minA.trans_lt (left_above h.frontA.aw z.time.2 h.negA h.ordA hl),
      (left_below h.frontB.aw h.posB h.maxB hq.1 hl).trans_le (by linarith only [hu])⟩
  · simp only [high,low,if_neg (not_lt_of_ge hr.le),value]
    exact ⟨h.minB.trans_lt (right_above h.frontB.aw h.posB h.ordB hr hq.2),
      (right_below h.frontC.aw h.maxC h.oneC hr hq.2).trans_le (by linarith only [hu])⟩

theorem Contacts.trials (z : s.Contacts d p c E) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : s.Good p ((d-1+c)/c) u v) (hq : q ∈ OpenUnit) :
    Trial d q v (E+c*u+(d-1+c)*v) (s.high p q u v) ∧
    Trial d q v (E+c*u+(d-1+c)*v) (s.low p q ((d-1+c)/c) u v) := by
  have h := z.tests hu hv hw
  by_cases hl : q < p
  · simp only [high,low,if_pos hl,value]
    exact ⟨h.frontA.trial (Or.inl rfl) hq,h.frontB.trial (Or.inr rfl) hq⟩
  · simp only [high,low,if_neg hl,value]
    exact ⟨h.frontB.trial (Or.inr rfl) hq,h.frontC.trial (Or.inl rfl) hq⟩

theorem Contacts.strict (z : s.Contacts d p c E) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : s.Good p ((d-1+c)/c) u v) (hq : q ∈ OpenUnit) (hne : q ≠ p) :
    E+c*u+(d-1+c)*v < risk d q u v := by
  let h := (d-1+c)/c
  obtain ⟨hh,hl⟩ := z.strict_early hu hv hw hq hne
  have hU : IsOpen {w | s.Good p h w v} :=
    (s.good_open p h).preimage (continuous_id'.prodMk continuous_const)
  have ev : ∀ᶠ w in 𝓝 u, s.Good p h w v := hU.mem_nhds hw
  have ha : ∀ᶠ w in 𝓝 u, -2*u < s.high p q w v :=
    (s.high_cont p q v).continuousAt.tendsto.eventually_const_lt hh
  have hb : ∀ᶠ w in 𝓝 u, s.low p q h w v < 2*u :=
    (s.low_cont p q h v).continuousAt.tendsto.eventually_lt_const hl
  obtain ⟨l,r,hmid,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ev.and (ha.and hb))
  obtain ⟨w,hw1,hw2⟩ := exists_between hmid.2
  have hm : w ∈ Ioo l r := ⟨hmid.1.trans hw1,hw2⟩
  obtain ⟨hw',hh',hl'⟩ := hr hm
  obtain ⟨h1,h2⟩ := z.trials (hu.trans hw1.le) hv hw' hq
  refine lt_of_lt_of_le ?_ (sandwich z.duty hq hu h1 h2 hh'.le hl'.le)
  linarith only [mul_lt_mul_of_pos_left hw1 z.design.coeff.1]

theorem Contacts.stable (z : s.Contacts d p c E) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : s.Good p ((d-1+c)/c) u v) :
    IsLeast (attainable d p u v) (E+c*u+(d-1+c)*v) ∧
    risk d p u v = E+c*u+(d-1+c)*v ∧
    ∀ q ∈ OpenUnit, q ≠ p → risk d p u v < risk d q u v := by
  have he := affine_upper z.duty z.design u v
  have h1 := (z.tests hu hv hw).lower z.duty z.time hu z.time
  have hb : BddBelow (attainable d p u v) := by
    refine ⟨0,?_⟩
    rintro B ⟨f,hf⟩
    let μ := Law.pair (Ioo_subset_Icc_self s.left) (Ioo_subset_Icc_self s.right)
      (Ioo_subset_Icc_self s.mid)
    have hh := hf μ (Sampling.inside_pair s.left s.right s.mid) μ.mean (μ.moment p)
      (by simpa using hv) (by simpa using hu)
    exact (abs_nonneg _).trans hh
  have hL : IsLeast (attainable d p u v) (E+c*u+(d-1+c)*v) :=
    ⟨he,fun _ hm => h1.trans (csInf_le hb hm)⟩
  exact ⟨hL,hL.csInf_eq,fun q hq hne => hL.csInf_eq.trans_lt (z.strict hu hv hw hq hne)⟩

end Sites

/-- The same first reading and the same affine rule are minimax throughout
a nontrivial rectangle of observation errors. The radius is exactly affine. -/
theorem stable_timing {d : ℝ} (hd : d ∈ OpenUnit) :
    ∃ p ∈ Ioo (2*d/3) d, ∃ c ∈ Ioo (1-d) 1, ∃ E > 0, ∃ δ > 0,
      Timing.Balanced d p c E ∧ Timing.risk d p = E ∧
      ∀ u ∈ Ico 0 δ, ∀ v ∈ Ico 0 δ,
        (∀ μ : Law, ∀ m n : ℝ, |m-μ.mean| ≤ v → |n-μ.moment p| ≤ u →
          |μ.peak d - Timing.rule d c E m n| ≤ E+c*u+(d-1+c)*v) ∧
        risk d p u v = E+c*u+(d-1+c)*v ∧
        ∀ q ∈ OpenUnit, q ≠ p → risk d p u v < risk d q u v := by
  obtain ⟨p,hp,c,hc,E,hE,h,he,_⟩ := Timing.optimal_window hd
  obtain ⟨l,t,r,hl,hlt,htr,hr,h1,h2,h3⟩ := h.contacts
  let s : Sites := ⟨l,t,r,hl,hlt,htr,hr⟩
  have z : s.Contacts d p c E := ⟨hd,h,h1,h2,h3⟩
  obtain ⟨δ,hδ,hw⟩ := s.small z.time ((d-1+c)/c)
  refine ⟨p,hp,c,hc,E,hE,δ,hδ,h,he,fun u hu v hv => ?_⟩
  exact ⟨fun μ _ _ hx hy => affine_safe hd h μ hx hy,
    (z.stable hu.1 hv.1 (hw u hu v hv)).2⟩

end PulseThermal.Robust
