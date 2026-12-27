import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
A current is measured in units of the chosen temperature coordinate.
On an element with primitive K and conductance scale w > 0 it is
w * (K x' - K x) in one experiment and w * (K y - K y') in the other.
The two experiments share the very same element.  No node ordering or
assumption on the intermediate temperatures is part of SP.
-/

namespace Diode
noncomputable section

inductive Material where
  | A | B | C
  deriving DecidableEq, Repr

open Material

def hp (a x : ℝ) := max (x - a) 0
def ramp (a d x : ℝ) := hp a x - hp d x

theorem hp_mono (a : ℝ) : Monotone (hp a) := by
  intro x y h
  exact max_le_max (sub_le_sub_right h _) le_rfl

theorem hp_low {a x : ℝ} (h : x ≤ a) : hp a x = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem hp_high {a x : ℝ} (h : a ≤ x) : hp a x = x - a :=
  max_eq_left (sub_nonneg.mpr h)

theorem ramp_mono {a d : ℝ} (had : a ≤ d) : Monotone (ramp a d) := by
  intro x y h
  unfold ramp
  rcases le_total y d with hy | hy
  · rw [hp_low hy, hp_low (h.trans hy)]
    exact sub_le_sub_right (hp_mono a h) _
  · rw [hp_high hy, hp_high (had.trans hy)]
    rcases le_total x a with hx | hx
    · rw [hp_low hx, hp_low (hx.trans had)]
      linarith
    · rw [hp_high hx]
      have : x - d ≤ hp d x := le_max_left _ _
      linarith

/-- Step laws with breakpoints a,d and high value 1+q. -/
def law (a d q : ℝ) : Material → ℝ → ℝ
  | A, x => x
  | B, x => x + q * ramp a d x
  | C, x => x + q * hp a x

theorem law_strict {a d q : ℝ} (ha : a ≤ d) (hq : 0 ≤ q)
    (m : Material) : StrictMono (law a d q m) := by
  intro x y h
  cases m with
  | A => exact h
  | B => exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (ramp_mono ha h.le) hq)
  | C => exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (hp_mono a h.le) hq)

/-- Two-terminal series-parallel networks. x,x' are forward temperatures
and y,y' are reverse temperatures, read from left to right. -/
inductive SP {ι : Type} (K : ι → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | link (m : ι) (w : ℝ) (hw : 0 < w) (x x' y y' : ℝ) :
      SP K x x' y y' (w * (K m x' - K m x)) (w * (K m y - K m y'))
  | series {x t x' y z y' f r : ℝ} :
      SP K x t y z f r → SP K t x' z y' f r → SP K x x' y y' f r
  | parallel {x x' y y' f r g s : ℝ} :
      SP K x x' y y' f r → SP K x x' y y' g s →
      SP K x x' y y' (f + g) (r + s)

variable {ι : Type} {K : ι → ℝ → ℝ} {x x' y y' f r : ℝ}

theorem SP.sign (h : SP K x x' y y' f r) (hk : ∀ m, StrictMono (K m)) :
    (x < x' ∧ 0 < f) ∨ (x = x' ∧ f = 0) ∨ (x' < x ∧ f < 0) := by
  induction h with
  | link m w hw u v a b =>
    rcases lt_trichotomy u v with huv | huv | huv
    · exact Or.inl ⟨huv, mul_pos hw (sub_pos.mpr (hk m huv))⟩
    · exact Or.inr (Or.inl ⟨huv, by rw [huv, sub_self, mul_zero]⟩)
    · exact Or.inr (Or.inr ⟨huv, mul_neg_of_pos_of_neg hw (sub_neg.mpr (hk m huv))⟩)
  | series _ _ ih jh =>
    rcases ih with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases jh with ⟨h₃,h₄⟩|⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
      first | solve | left; constructor <;> linarith
            | solve | right; left; constructor <;> linarith
            | solve | right; right; constructor <;> linarith
  | parallel _ _ ih jh =>
    rcases ih with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rcases jh with ⟨h₃,h₄⟩|⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
      first | solve | left; constructor <;> linarith
            | solve | right; left; constructor <;> linarith
            | solve | right; right; constructor <;> linarith

/-- A comparison curve that survives both series and parallel composition. -/
theorem SP.localCompare (h : SP K x x' y y' f r)
    (hk : ∀ m, StrictMono (K m)) {R : ℝ} (hc : 0 < R) (v : ℝ → ℝ)
    {a b : ℝ} (barrier : ∀ m s t, a ≤ s → s ≤ t → t ≤ b →
      K m t + R * K m (v t) ≤ K m s + R * K m (v s))
    (ha : a ≤ x) (hb : x' ≤ b)
    (hx : x ≤ x') (hy : v x ≤ y) (hy' : y' ≤ v x') :
    f ≤ R * r := by
  induction h with
  | link m w hw u u' a b =>
    have h₁ := barrier m _ _ ha hx hb
    have h₂ := mul_le_mul_of_nonneg_left ((hk m).monotone hy) hc.le
    have h₃ := mul_le_mul_of_nonneg_left ((hk m).monotone hy') hc.le
    have hh : K m u' - K m u ≤ R * (K m a - K m b) := by
      linarith
    exact (mul_le_mul_of_nonneg_left hh hw.le).trans_eq (by ring)
  | @series u t u' a z b j k left right ih jh =>
    have ht : u ≤ t ∧ t ≤ u' := by
      rcases left.sign hk with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
        rcases right.sign hk with ⟨h₃,h₄⟩|⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;>
        constructor <;> linarith
    rcases le_total z (v t) with hz | hz
    · exact ih ha (ht.2.trans hb) ht.1 hy hz
    · exact jh (ha.trans ht.1) hb ht.2 hz hy'
  | parallel _ _ ih jh =>
    rw [mul_add]
    exact add_le_add (ih ha hb hx hy hy') (jh ha hb hx hy hy')

theorem SP.compare (h : SP K x x' y y' f r)
    (hk : ∀ m, StrictMono (K m)) {R : ℝ} (hc : 0 < R) (v : ℝ → ℝ)
    (barrier : ∀ m, Antitone (fun z => K m z + R * K m (v z)))
    (hx : x ≤ x') (hy : v x ≤ y) (hy' : y' ≤ v x') :
    f ≤ R * r :=
  h.localCompare hk hc v (fun m _ _ _ e _ => barrier m e) le_rfl le_rfl hx hy hy'

end
end Diode

