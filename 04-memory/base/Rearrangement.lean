import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set

namespace Santos

/-- The signed input from the two bath histories, convolved against an age kernel. -/
noncomputable def response (k h : ℝ → ℝ) : ℝ :=
  ∫ s in Ici (0 : ℝ), h s * k s

/-- Recent bath differences are -1 and older differences are +1. -/
noncomputable def synchronous (a s : ℝ) : ℝ := if s ≤ a then -1 else 1

private theorem synchronous_measurable (a : ℝ) : Measurable (synchronous a) := by
  exact Measurable.piecewise measurableSet_Iic measurable_const measurable_const

private theorem synchronous_bound (a s : ℝ) : ‖synchronous a s‖ ≤ 1 := by
  unfold synchronous
  split <;> simp

/-- Among signed histories bounded by one with a fixed initial weighted mass,
the matched synchronous history minimizes every future response whose kernel
ratio to the initial kernel is nonincreasing in the age. -/
theorem threshold_minimizes_response {g k h : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a)
    (hg : IntegrableOn g (Ici 0)) (hk : IntegrableOn k (Ici 0))
    (hpos : ∀ s ∈ Ici (0 : ℝ), 0 < g s)
    (hratio : AntitoneOn (fun s => k s / g s) (Ici 0))
    (hh : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hb : ∀ s ∈ Ici (0 : ℝ), |h s| ≤ 1)
    (hmass : response g h = response g (synchronous a)) :
    response k (synchronous a) ≤ response k h := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let c := k a / g a
  have hsμ : ∀ᵐ s ∂μ, s ∈ Ici (0 : ℝ) := ae_restrict_mem measurableSet_Ici
  have bh : ∀ᵐ s ∂μ, ‖h s‖ ≤ 1 :=
    hsμ.mono fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs
  have bs : ∀ᵐ s ∂μ, ‖synchronous a s‖ ≤ 1 :=
    ae_of_all _ (synchronous_bound a)
  have ms : AEStronglyMeasurable (synchronous a) μ :=
    (synchronous_measurable a).aestronglyMeasurable
  have ig : Integrable g μ := hg
  have ik : Integrable k μ := hk
  have isg := ig.bdd_mul' ms bs
  have isk := ik.bdd_mul' ms bs
  have ihg := ig.bdd_mul' hh bh
  have ihk := ik.bdd_mul' hh bh
  have hp : ∀ᵐ s ∂μ, synchronous a s * k s - c * (synchronous a s * g s) ≤
      h s * k s - c * (h s * g s) := by
    filter_upwards [hsμ] with s hs
    have bounds := abs_le.mp (hb s hs)
    have cp := hpos s hs
    by_cases hsa : s ≤ a
    · have hr : c * g s ≤ k s := (le_div_iff₀ cp).mp (hratio hs ha hsa)
      have prod := mul_nonneg (sub_nonneg.mpr bounds.1) (sub_nonneg.mpr hr)
      simp only [synchronous, if_pos hsa]
      nlinarith only [prod]
    · have hr : k s ≤ c * g s := (div_le_iff₀ cp).mp (hratio ha hs (le_of_not_ge hsa))
      have prod := mul_nonneg (sub_nonneg.mpr bounds.2) (sub_nonneg.mpr hr)
      simp only [synchronous, if_neg hsa]
      nlinarith only [prod]
  have comp := integral_mono_ae (isk.sub (isg.const_mul c)) (ihk.sub (ihg.const_mul c)) hp
  change (∫ s, synchronous a s * k s - c * (synchronous a s * g s) ∂μ) ≤
    ∫ s, h s * k s - c * (h s * g s) ∂μ at comp
  rw [integral_sub isk (isg.const_mul c), integral_sub ihk (ihg.const_mul c),
    integral_const_mul, integral_const_mul] at comp
  change (∫ s, h s * g s ∂μ) = ∫ s, synchronous a s * g s ∂μ at hmass
  rw [hmass] at comp
  exact (sub_le_sub_iff_right _).mp comp

/-- The maximum balanced crossover uses the infimum over all future times. -/
noncomputable def crossoverMagnitude (initial : ℝ) (future : ℝ → ℝ) : ℝ :=
  min initial (-sInf (future '' Ici 0))

/-- A pointwise smaller future response and identical initial separation cannot
reduce the crossover magnitude. The lower-bound hypothesis makes the infimum
meaningful even when the extremum is not attained. -/
theorem crossoverMagnitude_mono {initial : ℝ} {u v : ℝ → ℝ}
    (hu : BddBelow (u '' Ici 0)) (h : ∀ t ∈ Ici (0 : ℝ), u t ≤ v t) :
    crossoverMagnitude initial v ≤ crossoverMagnitude initial u := by
  apply min_le_min_left
  apply neg_le_neg
  apply le_csInf
  · exact ⟨v 0, 0, (show (0 : ℝ) ≤ 0 from le_rfl), rfl⟩
  · rintro y ⟨t, ht, rfl⟩
    exact (csInf_le hu ⟨t,ht,rfl⟩).trans (h t ht)

end Santos
