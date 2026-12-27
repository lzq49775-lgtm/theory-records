import Rearrangement
import Response
import Mathlib.Topology.Order.IntermediateValue

/-! Reversed single-switch histories for nondecreasing kernel ratios. -/

open MeasureTheory Set Filter Santos
open scoped Topology

namespace SpectralMemory

/-- At fixed initial response the sign-reversed switch minimizes the response
for every kernel whose ratio to the initial kernel is nondecreasing. -/
theorem reverse_swap_minimizes_response {g k h : ℝ → ℝ} {w : ℝ}
    (hw : 0 ≤ w)
    (hg : IntegrableOn g (Ici 0)) (hk : IntegrableOn k (Ici 0))
    (hpos : ∀ s ∈ Ici (0 : ℝ), 0 < g s)
    (hratio : MonotoneOn (fun s => k s / g s) (Ici 0))
    (hh : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hb : ∀ s ∈ Ici (0 : ℝ), |h s| ≤ 1)
    (hmass : response g h = -response g (synchronous w)) :
    -response k (synchronous w) ≤ response k h := by
  have hr : AntitoneOn (fun s => -k s / g s) (Ici 0) := by
    intro x hx y hy hxy
    simpa only [neg_div] using neg_le_neg (hratio hx hy hxy)
  have hneg : response g (fun s => -h s) = response g (synchronous w) := by
    simpa only [response, neg_mul, integral_neg, neg_neg] using congrArg Neg.neg hmass
  have hcmp := threshold_minimizes_response (k := fun s => -k s) (h := fun s => -h s)
    hw hg hk.neg hpos hr hh.neg (fun s hs => by simpa only [abs_neg] using hb s hs) hneg
  simpa only [response, neg_mul, mul_neg, neg_neg, integral_neg] using hcmp

/-- The unit-mass tail attains every required interior matching value at
a finite nonnegative waiting time. -/
theorem exists_reverse_swap {g h : ℝ → ℝ}
    (hg : IntegrableOn g (Ici 0))
    (hnorm : (∫ s in Ici (0 : ℝ), g s) = 1)
    (hc : ContinuousOn (fun w => ∫ s in Ioi w, g s) (Ici 0))
    (hl : Tendsto (fun w => ∫ s in Ioi w, g s) atTop (𝓝 0))
    (hinterior : |response g h| < 1) :
    ∃ w ≥ 0, response g h = -response g (synchronous w) := by
  let u := (1 - response g h) / 2
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hinterior
  have hu : 0 < u := by unfold u; linarith
  obtain ⟨T, hT, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hl.eventually (gt_mem_nhds hu))).exists
  have hzero : (∫ s in Ioi (0 : ℝ), g s) = 1 := by
    rw [← integral_Ici_eq_integral_Ioi, hnorm]
  have hu0 : u ≤ ∫ s in Ioi (0 : ℝ), g s := by
    rw [hzero]
    unfold u
    linarith
  obtain ⟨w, hw, hwval⟩ := intermediate_value_Icc' hT
    (hc.mono Icc_subset_Ici_self) (show u ∈ Icc (∫ s in Ioi T, g s)
      (∫ s in Ioi (0 : ℝ), g s) from ⟨le_of_lt hsmall, hu0⟩)
  refine ⟨w, hw.1, ?_⟩
  change (∫ s in Ioi w, g s) = u at hwval
  rw [synchronous_response_eq_tail hw.1 hg, hnorm, hwval]
  unfold u
  linarith

#print axioms reverse_swap_minimizes_response
#print axioms exists_reverse_swap

end SpectralMemory
