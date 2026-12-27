import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite modal reduction and equality tests.
The hypotheses of the last lemma are the common observation stationarity equations.
No integral or asymptotic claims are assumed to have been checked here. -/

noncomputable section
namespace RampMemory
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def affine (z r θ : ℝ) : ℝ := z * (θ * (1 + r) - r)

def floorWeight (z r M : ℝ) : ℝ :=
  if z < 0 then max 0 ((-z * r - M) / (-z * (1 + r))) else 0

/-- A common supporting line for an arbitrary finite list of signed modal responses.
No monotonicity of the responses in the rates is assumed. -/
theorem support {z r : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ i, 0 ≤ r i)
    (hpairs : ∀ i j, z i < 0 → 0 < z j →
      (-z i) * z j * (r i - r j) ≤ M * ((-z i) * (1+r i) + z j * (1+r j))) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ i, affine (z i) (r i) θ ≤ M := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => floorWeight (z i) (r i) M) Finset.univ_nonempty
  let θ := floorWeight (z j) (r j) M
  refine ⟨θ, ?_, ?_, ?_⟩
  · unfold θ floorWeight
    split
    · exact le_max_left _ _
    · exact le_rfl
  · unfold θ floorWeight
    split
    next hn =>
      refine max_le zero_le_one ((div_le_iff₀ (mul_pos (neg_pos.mpr hn)
        (add_pos_of_pos_of_nonneg one_pos (hr j)))).mpr ?_)
      linarith
    next => exact zero_le_one
  · intro i
    unfold affine
    rcases lt_trichotomy (z i) 0 with hi|hi|hi
    · have hv : (-z i * r i - M) / (-z i * (1 + r i)) ≤ θ := by
        have hw : floorWeight (z i) (r i) M ≤ θ := hj i (Finset.mem_univ _)
        rw [floorWeight, if_pos hi] at hw
        exact (le_max_right _ _).trans hw
      have hm := (div_le_iff₀ (mul_pos (neg_pos.mpr hi)
        (add_pos_of_pos_of_nonneg one_pos (hr i)))).mp hv
      linarith only [hm]
    · simpa only [hi, zero_mul] using hM
    · have hd := mul_pos hi (add_pos_of_pos_of_nonneg one_pos (hr i))
      have h0 := div_nonneg (add_nonneg hM (mul_nonneg hi.le (hr i))) hd.le
      have hu : θ ≤ (M + z i * r i) / (z i * (1 + r i)) := by
        unfold θ floorWeight
        split
        next hn =>
          refine max_le h0 ((div_le_div_iff₀ (mul_pos (neg_pos.mpr hn)
            (add_pos_of_pos_of_nonneg one_pos (hr j))) hd).mpr ?_)
          linarith only [hpairs j i hn hi]
        next => exact h0
      linarith only [(le_div_iff₀ hd).mp hu]

omit [Nonempty ι] in
/-- If a finite positive mixture attains the supported margin, every modal
contribution is on the supporting line. Zero weights are to be discarded first. -/
theorem touching {z r p : ι → ℝ} {M θ : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hh : ∀ i, affine (z i) (r i) θ ≤ M)
    (hm : M ≤ min (∑ i, p i * z i) (-(∑ i, p i * (z i * r i)))) :
    ∀ i, affine (z i) (r i) θ = M := by
  have h := le_min_iff.mp hm
  have hg : M ≤ ∑ i, p i * affine (z i) (r i) θ := by
    calc
      M ≤ θ * (∑ i, p i * z i) + (1 - θ) * (-(∑ i, p i * (z i * r i))) := by
        linarith only [mul_le_mul_of_nonneg_left h.1 hθ,
          mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hθ')]
      _ = _ := by
        rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← sub_eq_add_neg,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold affine
        ring
  intro i
  by_contra hne
  have hu : (∑ j, p j * affine (z j) (r j) θ) < ∑ j, p j * M :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hh j) (hp j).le)
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hh i) hne) (hp i)⟩
  rw [← Finset.sum_mul, hs, one_mul] at hu
  exact (not_lt.mpr hg) hu

/-- At equality every pair of opposite signs saturates the two-mode bound. -/
theorem every_pair {z r p : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ i, 0 ≤ r i)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hpairs : ∀ i j, z i < 0 → 0 < z j →
      (-z i) * z j * (r i - r j) ≤ M * ((-z i) * (1+r i) + z j * (1+r j)))
    (hm : M ≤ min (∑ i, p i * z i) (-(∑ i, p i * (z i * r i)))) :
    ∀ i j, (-z i) * z j * (r i - r j) =
      M * ((-z i) * (1+r i) + z j * (1+r j)) := by
  obtain ⟨θ, hθ, hθ', hh⟩ := support hM hr hpairs
  have h := touching hp hs hθ hθ' hh hm
  intro i j
  have hi := h i
  have hj := h j
  unfold affine at hi hj
  linear_combination z j * (1 + r j) * hi - z i * (1 + r i) * hj

def peakScore (x : ℝ) : ℝ := x / (1 + Real.exp x)

/-- No three distinct scaled rates share an observation stationarity score. -/
theorem no_three_scores {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (h₁ : peakScore a = peakScore b) (h₂ : peakScore b = peakScore c) : False := by
  have cross {x y : ℝ} (e : peakScore x = peakScore y) :
      x * (1 + Real.exp y) = y * (1 + Real.exp x) := by
    have h₁x := add_pos one_pos (Real.exp_pos x)
    have h₁y := add_pos one_pos (Real.exp_pos y)
    exact le_antisymm ((div_le_div_iff₀ h₁x h₁y).mp e.le)
      ((div_le_div_iff₀ h₁y h₁x).mp e.ge)
  have h := strictConvexOn_exp.slope_strict_mono_adjacent
    (Set.mem_univ a) (Set.mem_univ c) hab hbc
  have h' := (div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)).mp h
  linarith only [cross h₁, cross h₂, cross (h₁.trans h₂), h']

/-- Algebraic sign comparison for the clamped descending ramp. -/
theorem ramp_order {d h₁ h₂ b₁ b₂ s₁ s₂ : ℝ}
    (hb₁ : h₁ ≤ b₁) (hb₂ : -b₂ ≤ h₂)
    (hlip : h₁ - h₂ ≤ s₂ - s₁)
    (hc : max (-b₁) (min b₁ (d - s₁)) < h₁) :
    max (-b₂) (min b₂ (d - s₂)) ≤ h₂ := by
  apply max_le hb₂
  have hh := (max_lt_iff.mp hc).2
  rcases lt_or_ge (d - s₁) b₁ with h|h
  · rw [min_eq_right h.le] at hh
    exact (min_le_right _ _).trans (by linarith only [hh, hlip])
  · rw [min_eq_left h] at hh
    exact False.elim (not_lt.mpr hb₁ hh)

/-- Exact deficit split before taking any limits, with x,y the two decays. -/
theorem deficit_split {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let D := (1+x)/B + (1+y)/A
    9 * (1/3 - (x-y)/D) =
      3 / D * ((1+x) * (1-B) / B + (1+y) * (1-A) / A + 2*(1-x) + 4*y) := by
  dsimp only
  have hd := add_pos (div_pos (add_pos_of_pos_of_nonneg one_pos hx) hb)
    (div_pos (add_pos_of_pos_of_nonneg one_pos hy) ha)
  field_simp
  ring

#print axioms support
#print axioms every_pair
#print axioms no_three_scores
#print axioms ramp_order
#print axioms deficit_split
end RampMemory
