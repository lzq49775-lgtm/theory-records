import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact, one-sided supporting lines at a finite set of rational knots. -/
open Finset
namespace Tilt

def tail (t c : ℚ) := max (c - t) 0
def mark (t u c : ℚ) := if t < c then 1 else if c = t then u else 0

theorem mark_bounds {u : ℚ} (hu : 0 ≤ u) (hu' : u ≤ 1) (t c : ℚ) :
    0 ≤ mark t u c ∧ mark t u c ≤ 1 := by
  unfold mark
  split_ifs <;> constructor <;> linarith (config := {splitNe := true})

theorem mark_mono {u : ℚ} (hu : 0 ≤ u) (hu' : u ≤ 1) {c r : ℚ} (hr : r ≤ c) (t : ℚ) :
    mark t u r ≤ mark t u c := by
  unfold mark
  split_ifs <;> linarith (config := {splitNe := true})

theorem mark_affine (t u c : ℚ) :
    mark t u c = mark t 0 c + u * (mark t 1 c - mark t 0 c) := by
  unfold mark
  split_ifs <;> ring

theorem support {u : ℚ} (hu : 0 ≤ u) (hu' : u ≤ 1) (t c x : ℚ) :
    tail t c - (x-t) * mark t u c ≤ tail x c := by
  unfold tail mark
  split_ifs with h h'
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    linarith [le_max_left (c-x) (0:ℚ)]
  · subst c
    rw [sub_self, max_self]
    rcases le_total x t with hx|hx
    · nlinarith [le_max_left (t-x) (0:ℚ)]
    · nlinarith [le_max_right (t-x) (0:ℚ)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    linarith [le_max_right (c-x) (0:ℚ)]

/-- An exact chord, allowing both endpoints to be knots. -/
theorem chord {a b c : ℚ} (hab : a ≤ b) (h : c ≤ a ∨ b ≤ c) :
    tail b c = tail a c - (b-a)*mark a 0 c ∧
    tail a c = tail b c - (a-b)*mark b 1 c := by
  unfold tail mark
  rcases h with h|h
  · rw [max_eq_right (sub_nonpos.mpr (h.trans hab)), max_eq_right (sub_nonpos.mpr h)]
    split_ifs <;> constructor <;> linarith (config := {splitNe := true})
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr (hab.trans h))]
    split_ifs <;> constructor <;> linarith (config := {splitNe := true})

def Adj (B : Finset ℚ) (a b : ℚ) := a < b ∧ ∀ c ∈ B, c ≤ a ∨ b ≤ c

/-- A clipped nonnegative ray. Slopes at the final knot are supplied by the
affine tail. The proof does not require strict convexity or a unique minimizer. -/
theorem choose_knot (B : Finset ℚ) (h0 : 0 ∈ B) (f : ℚ → ℚ) (g : ℚ → ℚ → ℚ)
    (hr : ∀ a b, Adj B a b → f b = f a + (b-a)*g a 0)
    (hl : ∀ a b, Adj B a b → f a = f b + (a-b)*g b 1)
    (ht : ∀ a, (∀ c ∈ B, c ≤ a) → 0 ≤ g a 0)
    (ha : ∀ a u, g a u = g a 0 + u*(g a 1 - g a 0)) :
    ∃ t ∈ B, 0 ≤ t ∧ (∀ c ∈ B, 0 ≤ c → f t ≤ f c) ∧
    ∃ u : ℚ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ g t u ∧ t * g t u = 0 := by
  let C := B.filter fun c => 0 ≤ c
  have hz : 0 ∈ C := mem_filter.mpr ⟨h0, le_rfl⟩
  obtain ⟨t, htC, hmin⟩ := exists_min_image C f ⟨0,hz⟩
  obtain ⟨htB,ht0⟩ := mem_filter.mp htC
  refine ⟨t,htB,ht0,fun c hc hc0 => hmin c (mem_filter.mpr ⟨hc,hc0⟩), ?_⟩
  have hp : 0 ≤ g t 0 := by
    by_cases h : (B.filter fun c => t < c).Nonempty
    · obtain ⟨b,hb,hm⟩ := exists_min_image _ id h
      obtain ⟨hbB,htb⟩ := mem_filter.mp hb
      have hadj : Adj B t b := by
        refine ⟨htb,fun c hc => ?_⟩
        exact or_iff_not_imp_left.mpr fun hn => hm c (mem_filter.mpr ⟨hc,lt_of_not_ge hn⟩)
      have hfb := hmin b (mem_filter.mpr ⟨hbB,ht0.trans htb.le⟩)
      rw [hr t b hadj] at hfb
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (b-t)*g t 0) (sub_pos.mpr htb)
    · exact ht t fun c hc => le_of_not_gt fun htc => h ⟨c,mem_filter.mpr ⟨hc,htc⟩⟩
  rcases ht0.eq_or_lt with ht0|ht0
  · exact ⟨0,le_rfl,zero_le_one,hp,by rw [← ht0,zero_mul]⟩
  have hm : (C.filter fun c => c < t).Nonempty := ⟨0,mem_filter.mpr ⟨hz,ht0⟩⟩
  obtain ⟨a,haa,hmax⟩ := exists_max_image _ id hm
  obtain ⟨hac,hat⟩ := mem_filter.mp haa
  have hadj : Adj B a t := by
    refine ⟨hat,fun c hc => ?_⟩
    by_cases h : c ≤ a
    · exact Or.inl h
    exact Or.inr (le_of_not_gt fun hct => h (hmax c (mem_filter.mpr
      ⟨mem_filter.mpr ⟨hc,((mem_filter.mp hac).2.trans (lt_of_not_ge h).le)⟩,hct⟩)))
  have hfa := hmin a hac
  rw [hl a t hadj] at hfa
  have hn : g t 1 ≤ 0 := by
    apply le_of_not_gt
    intro h
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hat) h]
  rcases hp.eq_or_lt with hp|hp
  · exact ⟨0,le_rfl,zero_le_one,hp.le,by rw [← hp,mul_zero]⟩
  let u := g t 0 / (g t 0 - g t 1)
  have hd : 0 < g t 0 - g t 1 := by linarith
  have hu : 0 ≤ u := div_nonneg hp.le hd.le
  have hu' : u ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hgu : g t u = 0 := by
    rw [ha]
    unfold u
    field_simp
    ring
  exact ⟨u,hu,hu',hgu.ge,by rw [hgu,mul_zero]⟩

end Tilt
