import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sharp two-point bound for balanced temperature reversal. -/

noncomputable section
namespace SpectralMemory

variable {ι : Type*} [Fintype ι]

def bound (A B x y : ℝ) : ℝ := A*B*(x-y) / (A*(1+x) + B*(1+y))

/-- An affine majorant on the entire rectangle of allowed modal values. -/
theorem mode_bound {A B x y z r : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hz : -A ≤ z) (hz' : z ≤ B) (hr : y ≤ r) (hr' : r ≤ x) :
    (A*x+B*y)*z - (A+B)*(z*r) ≤ A*B*(x-y) := by
  rcases le_total 0 (A*x+B*y-(A+B)*r) with h | h
  · have h₁ := mul_le_mul_of_nonneg_right hz' h
    have h₂ := mul_le_mul_of_nonneg_left hr (mul_nonneg hb (add_nonneg ha hb))
    linarith only [h₁,h₂]
  · have h₁ := mul_le_mul_of_nonpos_right hz h
    have h₂ := mul_le_mul_of_nonneg_left hr' (mul_nonneg ha (add_nonneg ha hb))
    linarith only [h₁,h₂]

/-- The weights can include zeros. There is no restriction on the number of modes. -/
theorem finite_bound {p z r : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : ∀ i, -A ≤ z i) (hz' : ∀ i, z i ≤ B)
    (hr : ∀ i, y ≤ r i) (hr' : ∀ i, r i ≤ x) :
    min (∑ i, p i * z i) (-(∑ i, p i * (z i * r i))) ≤ bound A B x y := by
  let c := A*x+B*y
  let d := A+B
  have hc : 0 ≤ c := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)
  have hd : 0 < d := add_pos ha hb
  have H : (∑ i, (c * (p i * z i) - d * (p i * (z i * r i)))) ≤
      ∑ i, p i * (A*B*(x-y)) := by
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left
      (mode_bound ha.le hb.le (hz i) (hz' i) (hr i) (hr' i)) (hp i)
    unfold c d
    linarith only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, hs, one_mul] at H
  let u := ∑ i, p i * z i
  let v := -(∑ i, p i * (z i * r i))
  change min u v ≤ bound A B x y
  unfold bound
  rw [show A*(1+x)+B*(1+y) = c+d by unfold c d; ring]
  apply (le_div_iff₀ (add_pos_of_nonneg_of_pos hc hd)).mpr
  have H' : c * u + d * v ≤ A*B*(x-y) := by
    unfold u v
    rw [mul_neg, ← sub_eq_add_neg]
    exact H
  linarith only [H', mul_le_mul_of_nonneg_left (min_le_left u v) hc,
    mul_le_mul_of_nonneg_left (min_le_right u v) hd.le]

/-- The slow mode has weight q, the fast mode has weight 1-q.
The two signed margins are equal and attain the upper bound. -/
theorem attain {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      q*(-A) + (1-q)*B = bound A B x y ∧
      -(q*((-A)*x) + (1-q)*(B*y)) = bound A B x y := by
  have U := mul_pos ha (add_pos_of_pos_of_nonneg one_pos hx)
  have V := mul_pos hb (add_pos_of_pos_of_nonneg one_pos hy)
  have D := add_pos U V
  refine ⟨B*(1+y)/(A*(1+x)+B*(1+y)), div_pos V D, (div_lt_one D).mpr ?_, ?_, ?_⟩
  · exact lt_add_of_pos_left _ U
  · unfold bound
    field_simp
    ring
  · unfold bound
    field_simp
    ring

def relax (p rate : ι → ℝ) (s : ℝ) := ∑ i, p i * Real.exp (-rate i * s)

def swapGap (p rate : ι → ℝ) (w t : ℝ) := relax p rate t - 2 * relax p rate (t+w)

theorem swapGap_modes (p rate : ι → ℝ) (w t : ℝ) :
    swapGap p rate w t =
      ∑ i, p i * ((1-2*Real.exp (-rate i*w))*Real.exp (-rate i*t)) := by
  unfold swapGap relax
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add, Real.exp_add]
  ring

/-- At fixed swap age w and observation time t the entire rate band
is bounded by the same two endpoint modes. -/
theorem swap_bound {p rate : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {l u w t : ℝ} (hl : ∀ i, l ≤ rate i) (hu : ∀ i, rate i ≤ u)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (ha : 0 < 2*Real.exp (-l*w)-1)
    (hb : 0 < 1-2*Real.exp (-u*w)) :
    min (swapGap p rate w 0) (-swapGap p rate w t) ≤
      bound (2*Real.exp (-l*w)-1) (1-2*Real.exp (-u*w))
        (Real.exp (-l*t)) (Real.exp (-u*t)) := by
  rw [swapGap_modes, swapGap_modes]
  simp only [mul_zero, Real.exp_zero, mul_one]
  apply finite_bound hp hs ha hb (Real.exp_pos _).le (Real.exp_pos _).le
  · intro i
    linarith only [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hl i)) hw)]
  · intro i
    linarith only [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hu i)) hw)]
  · exact fun i => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hu i)) ht)
  · exact fun i => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hl i)) ht)

#print axioms swap_bound
#print axioms attain
end SpectralMemory
