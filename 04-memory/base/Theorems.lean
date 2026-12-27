import History
import Limit
import Sharp

/-! Sharp balanced reversal bounds for finite mixtures with positive rates.
The upper bound quantifies over every bounded measurable preparation.
For sharpness even two modes and one switch suffice. -/

noncomputable section
open MeasureTheory Set Santos
namespace SpectralMemory

def switched (w s : ℝ) := -synchronous w s

theorem switched_allowed (w : ℝ) : allowed (switched w) := by
  have hm : Measurable (synchronous w) :=
    Measurable.piecewise measurableSet_Iic measurable_const measurable_const
  refine ⟨hm.neg.aestronglyMeasurable, ?_⟩
  intro s _
  unfold switched synchronous
  split <;> simp

theorem switched_gap {ι : Type*} [Fintype ι] (p : ι → ℝ) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    gap p r (switched w) t = swapGap p r w t := by
  rw [← swap_response p hr hw ht]
  simp only [gap, response, switched, neg_mul, integral_neg]

def endpoints (l u : ℝ) (i : Bool) := if i then l else u

/-- Each admissible point of the envelope is an actual two-mode response. -/
theorem realize_envelope {l u w t : ℝ} (hl : 0 < l) (hu : l < u)
    (hw : 0 ≤ w) (ht : 0 ≤ t)
    (ha : 0 < 2*Real.exp (-l*w)-1) (hb : 0 < 1-2*Real.exp (-u*w)) :
    ∃ p : Bool → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      gap p (endpoints l u) (switched w) 0 = envelope l u w t ∧
      -gap p (endpoints l u) (switched w) t = envelope l u w t := by
  have hr : ∀ i, 0 < endpoints l u i := by
    intro i
    cases i
    · exact hl.trans hu
    · exact hl
  obtain ⟨p,hp,hs,hi,hf⟩ := swap_attain (t := t) ha hb
  refine ⟨p,hp,hs,?_,?_⟩
  · rw [switched_gap p hr hw le_rfl]
    exact hi
  · rw [switched_gap p hr hw ht]
    exact hf

/-- The two endpoints and one bath switch can match or exceed any
positive balanced margin in the band at the same observation time. -/
theorem endpoint_dominance {ι : Type*} [Fintype ι] {p r : ι → ℝ}
    {l u t : ℝ} {h : ℝ → ℝ} (hl : 0 < l) (hu : l < u)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hlo : ∀ i, l ≤ r i) (hhi : ∀ i, r i ≤ u)
    (hh : allowed h) (ht : 0 ≤ t) (hm : 0 < margin p r h t) :
    ∃ w ≥ 0, ∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i) = 1 ∧
      allowed (switched w) ∧
      margin p r h t ≤ margin q (endpoints l u) (switched w) t ∧
      margin q (endpoints l u) (switched w) t = envelope l u w t := by
  obtain ⟨w,hw,ha,hb,hm'⟩ := band_reduction hp hs (fun i => hl.trans_le (hlo i))
    hlo hhi hh ht hm
  obtain ⟨q,hq,hqs,hi,hf⟩ := realize_envelope hl hu hw ht ha hb
  have he : margin q (endpoints l u) (switched w) t = envelope l u w t := by
    unfold margin
    rw [hi, hf, min_self]
  exact ⟨w,hw,q,hq,hqs,switched_allowed w,hm'.trans_eq he.symm,he⟩

theorem bound_lt_third {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B)
    (ha' : A ≤ 1) (hb' : B < 1) (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) :
    bound A B x y < 1/3 := by
  have D := add_pos (mul_pos ha (add_pos one_pos hx)) (mul_pos hb (add_pos one_pos hy))
  unfold bound
  apply (div_lt_div_iff₀ D (by norm_num : (0 : ℝ) < 3)).mpr
  have h₁ : A*B*x < A*x := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right ha hb') hx
  have h₂ : A*B*x < A := h₁.trans_le (mul_le_of_le_one_right ha.le hx')
  have h₃ : A*B*x ≤ B := (mul_le_of_le_one_right (mul_pos ha hb).le hx').trans
    (mul_le_of_le_one_left hb.le ha')
  linarith only [h₁,h₂,h₃,mul_pos hb hy,mul_pos (mul_pos ha hb) hy]

/-- No finite positive spectrum can realize the universal ceiling. -/
theorem strict_third {ι : Type*} [Fintype ι] {p r : ι → ℝ}
    {t : ℝ} {h : ℝ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : ∀ i, 0 < r i) (hh : allowed h) (ht : 0 ≤ t) :
    margin p r h t < 1/3 := by
  by_cases hm : 0 < margin p r h t
  · have hu : ∀ i, r i ≤ ∑ j, r j := fun i =>
      Finset.single_le_sum (fun j _ => (hr j).le) (Finset.mem_univ i)
    obtain ⟨w,_,ha,hb,hm'⟩ := band_reduction hp hs hr (fun i => (hr i).le) hu hh ht hm
    refine hm'.trans_lt (bound_lt_third ha hb ?_ ?_ (Real.exp_pos _) ?_ (Real.exp_pos _))
    · simp
      norm_num
    · linarith only [Real.exp_pos (-(∑ j, r j)*w)]
    · simp
  · exact (le_of_not_gt hm).trans_lt (by norm_num)

/-- Even with w = t = 1, two finite positive rates suffice to defeat
every proposed universal upper bound below one third. -/
theorem optimal_constant {b : ℝ} (hb : b < 1/3) :
    ∃ p r : Bool → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, 0 < r i) ∧ allowed (switched 1) ∧ b < margin p r (switched 1) 1 := by
  obtain ⟨l,u,hl,hu,hA,hB,hb'⟩ := approach_third hb
  obtain ⟨p,hp,hs,hi,hf⟩ := realize_envelope hl hu zero_le_one zero_le_one hA hB
  refine ⟨p,endpoints l u,hp,hs,?_,switched_allowed 1,?_⟩
  · intro i
    cases i
    · exact hl.trans hu
    · exact hl
  · unfold margin
    rw [hi,hf,min_self]
    exact hb'

#print axioms endpoint_dominance
#print axioms strict_third
#print axioms optimal_constant
end SpectralMemory
