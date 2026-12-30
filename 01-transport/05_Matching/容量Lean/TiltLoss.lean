import TiltStar

/-! A signed coordinate per prefix. No positive-part loss assumption on z. -/
open Finset
namespace Tilt
variable {E J : Type} [Fintype E] [Fintype J] (P : Data E J)

omit [Fintype E] in
theorem two_terms (e : E) (v : J → ℚ) {b : ℚ} (hb : 0 ≤ b)
    (hv : ∀ j, v j ≤ b) (hz : ∀ j, P.r e j = P.c j → v j = 0) :
    ∑ j, v j ≤ 2*b := by
  let C := univ.filter fun j => P.r e j ≠ P.c j
  have hs : ∑ j ∈ C, v j = ∑ j, v j := by
    apply sum_subset (subset_univ C)
    intro j hj hnj
    exact hz j (by_contra fun h' => hnj (mem_filter.mpr ⟨hj,h'⟩))
  have hcard : (C.card : ℚ) ≤ 2 := by exact_mod_cast P.rank e
  have ha := sum_le_card_nsmul C v b fun j _ => hv j
  rw [nsmul_eq_mul,hs] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right hcard hb)

omit [Fintype E] in
theorem d_bounds {t u : ℚ} (hu : 0 ≤ u) (hu' : u ≤ 1) (e : E) :
    0 ≤ d P t u e ∧ d P t u e ≤ 2 := by
  unfold d total
  rw [← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun j _ => sub_nonneg.mpr (mark_mono hu hu' (P.dec e j) t)
  · have hb (j : J) : mark t u (P.c j) - mark t u (P.r e j) ≤ 1 := by
      linarith [(mark_bounds hu hu' t (P.c j)).2, (mark_bounds hu hu' t (P.r e j)).1]
    simpa only [mul_one] using two_terms P e _ zero_le_one hb (fun j h' => by simp [h'])

omit [Fintype E] in
/-- Even preassignments that have not begun are allowed. The only supply
bound used is that prefix supply does not exceed the total preassignment. -/
theorem z_lower {t u : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 1) (e : E) :
    -(2*t) ≤ z P t u e := by
  let v (j : J) := P.c j - P.r e j - (tail t (P.c j) - tail t (P.r e j))
  have hv (j : J) : v j ≤ t := by
    have hr : tail t (P.r e j) ≤ P.r e j :=
      max_le (by linarith) (P.pos e j)
    unfold v
    have hc : P.c j - t ≤ tail t (P.c j) := le_max_left _ _
    linarith
  have bound := two_terms P e v ht hv fun j he => by simp [v,he]
  unfold v at bound
  simp only [sum_sub_distrib] at bound
  have pre := P.pre e
  rw [sum_sub_distrib] at pre
  unfold z w h total
  linarith [mul_nonneg ht (d_bounds P (t := t) hu hu' e).1]

structure Deletion (y X : E → ℚ) (A : ℚ) where
  δ : E → ℚ
  pos : ∀ e, 0 ≤ δ e
  mass : ∑ e, δ e ≤ A

def Kept {y X : E → ℚ} {A : ℚ} (D : Deletion y X A) (g : E → ℚ) :=
  dot y g - dot X g = dot D.δ g

theorem saved {y X : E → ℚ} {A b : ℚ} (D : Deletion y X A) (g : E → ℚ)
    (hk : Kept D g) (hb : 0 ≤ b) (hg : ∀ e, -b ≤ g e) :
    -(A*b) ≤ dot y g - dot X g := by
  rw [hk]
  calc
    _ ≤ -(∑ e, D.δ e) * b := by
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right D.mass hb)
    _ = ∑ e, D.δ e * (-b) := by rw [← sum_mul,mul_neg,neg_mul]
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hg e) (D.pos e)

theorem lost {y X : E → ℚ} {A b : ℚ} (D : Deletion y X A) (g : E → ℚ)
    (hk : Kept D g) (hb : 0 ≤ b) (hg : ∀ e, g e ≤ b) :
    dot y g - dot X g ≤ A*b := by
  rw [hk]
  calc
    _ ≤ ∑ e, D.δ e * b := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hg e) (D.pos e)
    _ ≤ A*b := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right D.mass hb

end Tilt
