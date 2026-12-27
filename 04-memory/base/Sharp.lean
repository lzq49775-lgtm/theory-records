import Envelope

namespace SpectralMemory

/-- The two endpoint rates realize both margins of the envelope at once.
The index true denotes the slow mode, and false denotes the fast one. -/
theorem swap_attain {l u w t : ℝ} (ha : 0 < 2*Real.exp (-l*w)-1)
    (hb : 0 < 1-2*Real.exp (-u*w)) :
    ∃ p : Bool → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      swapGap p (fun i : Bool => if i then l else u) w 0 =
        bound (2*Real.exp (-l*w)-1) (1-2*Real.exp (-u*w))
          (Real.exp (-l*t)) (Real.exp (-u*t)) ∧
      -swapGap p (fun i : Bool => if i then l else u) w t =
        bound (2*Real.exp (-l*w)-1) (1-2*Real.exp (-u*w))
          (Real.exp (-l*t)) (Real.exp (-u*t)) := by
  obtain ⟨q, hq, hq', h₀, ht⟩ := attain ha hb (Real.exp_pos (-l*t)).le (Real.exp_pos (-u*t)).le
  let p := fun i : Bool => if i then q else 1-q
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact sub_pos.mpr hq'
    · exact hq
  · rw [Fintype.sum_bool]
    change q + (1-q) = 1
    ring
  · rw [swapGap_modes, Fintype.sum_bool]
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [neg_sub] at h₀
    exact h₀
  · rw [swapGap_modes, Fintype.sum_bool]
    rw [neg_sub] at ht
    exact ht

#print axioms swap_attain

end SpectralMemory
