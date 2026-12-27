import Secants

/-!
Building two-field certificates by selecting the larger or smaller first
component at each point, with a common second component. Each side of a
horizontal interface may use different lower and upper envelopes.
-/
namespace Diode.Patch
open Aux
noncomputable section

abbrev Scalar := ℝ → ℝ → ℝ
def pair (F : Scalar) (G : ℝ → ℝ) : Field := fun x y => (F x y,G y)
def Good (K : ℝ → ℝ) (F : Scalar) (G : ℝ → ℝ) (L c d : ℝ) :=
  Safe K (pair F G) 0 L c d

variable {K G : ℝ → ℝ} {F P : Scalar} {L c d : ℝ}

theorem Good.sup (a : Good K F G L c d) (b : Good K P G L c d) :
    Good K (fun x y => max (F x y) (P x y)) G L c d := by
  intro x y X Y hx hx' hy hy' hX hX' hY hY'
  have ha := a hx hx' hy hy' hX hX' hY hY'
  have hb := b hx hx' hy hy' hX hX' hY hY'
  simp only [sec,pair] at *
  rcases le_total (K x) (K X) with o|o
  · rcases le_total (F X Y) (P X Y) with t|t
    · rw [max_eq_right t]
      exact le_trans (posSide (sub_nonneg.mpr o) (le_max_right (F x y) (P x y))) hb
    · rw [max_eq_left t]
      exact le_trans (posSide (sub_nonneg.mpr o) (le_max_left (F x y) (P x y))) ha
  · rcases le_total (F x y) (P x y) with t|t
    · rw [max_eq_right t]
      exact le_trans (negSide (sub_nonpos.mpr o) (le_max_right (F X Y) (P X Y))) hb
    · rw [max_eq_left t]
      exact le_trans (negSide (sub_nonpos.mpr o) (le_max_left (F X Y) (P X Y))) ha
where
  posSide {k r s z : ℝ} {w : ℝ} (hk : 0 ≤ k) (hr : r ≤ s) :
      k * (z-s) + w ≤ k * (z-r) + w :=
    add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hr _) hk) _
  negSide {k r s z : ℝ} {w : ℝ} (hk : k ≤ 0) (hr : r ≤ s) :
      k * (s-z) + w ≤ k * (r-z) + w :=
    add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_right hr _) hk) _

theorem Good.inf (a : Good K F G L c d) (b : Good K P G L c d) :
    Good K (fun x y => min (F x y) (P x y)) G L c d := by
  intro x y X Y hx hx' hy hy' hX hX' hY hY'
  have ha := a hx hx' hy hy' hX hX' hY hY'
  have hb := b hx hx' hy hy' hX hX' hY hY'
  simp only [sec,pair] at *
  rcases le_total (K x) (K X) with o|o
  · rcases le_total (F x y) (P x y) with t|t
    · rw [min_eq_left t]
      exact le_trans (lo (sub_nonneg.mpr o) (min_le_left (F X Y) (P X Y))) ha
    · rw [min_eq_right t]
      exact le_trans (lo (sub_nonneg.mpr o) (min_le_right (F X Y) (P X Y))) hb
  · rcases le_total (F X Y) (P X Y) with t|t
    · rw [min_eq_left t]
      exact le_trans (hi (sub_nonpos.mpr o) (min_le_left (F x y) (P x y))) ha
    · rw [min_eq_right t]
      exact le_trans (hi (sub_nonpos.mpr o) (min_le_right (F x y) (P x y))) hb
where
  lo {k r s z w : ℝ} (hk : 0 ≤ k) (hr : r ≤ s) :
      k * (r-z) + w ≤ k * (s-z) + w :=
    add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hr _) hk) _
  hi {k r s z w : ℝ} (hk : k ≤ 0) (hr : r ≤ s) :
      k * (z-r) + w ≤ k * (z-s) + w :=
    add_le_add_right (mul_le_mul_of_nonpos_left (sub_le_sub_left hr _) hk) _

theorem flat (hk : Monotone K) (hg : Antitone G) {B : ℝ → ℝ}
    (hb : Antitone B) : Good K (fun x _ => B x) G L c d := by
  intro x y X Y _ _ _ _ _ _ _ _
  simp only [sec,pair]
  apply add_nonpos
  · rcases le_total x X with t|t
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hk t)) (sub_nonpos.mpr (hb t))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hk t)) (sub_nonneg.mpr (hb t))
  · rcases le_total y Y with t|t
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hk t)) (sub_nonpos.mpr (hg t))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hk t)) (sub_nonneg.mpr (hg t))

theorem envelope {U B : ℝ → ℝ} (hk : Monotone K) (hb : Monotone B)
    (hu : ∀ x X, 0 ≤ x → x ≤ X → X ≤ L → K X - K x ≤ U X - U x)
    (hl : ∀ y Y, c ≤ y → y ≤ Y → Y ≤ d → B Y - B y ≤ K Y - K y)
    (h a b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Good K (fun x y => a - s*(U x + 2*h*B y)) (fun y => b - s*h^2*B y) L c d := by
  intro x y X Y hx hx' hy hy' hX hX' hY hY'
  have u : 0 ≤ (K X-K x) * ((U X-U x) - (K X-K x)) := by
    rcases le_total x X with t|t
    · exact mul_nonneg (sub_nonneg.mpr (hk t)) (sub_nonneg.mpr (hu _ _ hx t hX'))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hk t)) (by linarith only [hu _ _ hX t hx'])
  have v : 0 ≤ (B Y-B y) * ((K Y-K y) - (B Y-B y)) := by
    rcases le_total y Y with t|t
    · exact mul_nonneg (sub_nonneg.mpr (hb t)) (sub_nonneg.mpr (hl _ _ hy t hY'))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hb t)) (by linarith only [hl _ _ hY t hy'])
  simp only [sec,pair]
  linarith only [mul_nonneg hs u, mul_nonneg hs (mul_nonneg (sq_nonneg h) v),
    mul_nonneg hs (sq_nonneg (K X-K x + h*(B Y-B y)))]

theorem scaled {U B : ℝ → ℝ} (hk : Monotone K) (hb : Monotone B) {w : ℝ} (hw : 0 < w)
    (hu : ∀ x X, 0 ≤ x → x ≤ X → X ≤ L → w*(K X - K x) ≤ U X - U x)
    (hl : ∀ y Y, c ≤ y → y ≤ Y → Y ≤ d → B Y - B y ≤ w*(K Y - K y))
    (h a b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Good K (fun x y => a - s*(U x + 2*h*B y)) (fun y => b - s*h^2*B y) L c d := by
  have t := envelope (L := L) (K := fun z => w * K z) (U := U) (B := B) (c := c) (d := d)
    (fun _ _ r => mul_le_mul_of_nonneg_left (hk r) hw.le) hb
    (fun x X g r e => by rw [← mul_sub]; exact hu _ _ g r e)
    (fun y Y g r e => by rw [← mul_sub]; exact hl _ _ g r e) h a b hs
  intro x y X Y hx hx' hy hy' hX hX' hY hY'
  have v := t hx hx' hy hy' hX hX' hY hY'
  simp only [sec,pair] at v ⊢
  apply nonpos_of_mul_nonpos_right _ hw
  linarith only [v]

end
end Diode.Patch

