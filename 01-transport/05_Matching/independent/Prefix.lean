import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Equiv.Basic

/-! Finite support certificates for the PFCT-S comparison. No hypothesis
about an optimum solution, an approximation factor or a measured test. -/
open Finset Function
namespace Prefix

variable {E R C : Type} [Fintype E] [Fintype R] [Fintype C]

/-- Up to twice the surplus, every remaining edge is incident to a singleton
fibre of this endpoint map. The exceptional set is given by a section and
the other edges in the same fibres. -/
theorem exceptions (f : E → R) (hf : Surjective f) :
    ∃ bad : Finset E,
      bad.card ≤ 2 * (Fintype.card E - Fintype.card R) ∧
      ∀ x : E, x ∉ bad → ∀ y : E, f y = f x → y = x := by
  classical
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  have hs' : Injective s := hs.injective
  let A := (univ : Finset R).image s
  let U := (univ : Finset E) \ A
  have hU : U.card = Fintype.card E - Fintype.card R := by
    unfold U
    rw [card_sdiff (subset_univ _), card_univ]
    unfold A
    rw [card_image_of_injective _ hs', card_univ]
  have left (x : E) (hx : x ∉ U) : s (f x) = x := by
    have hA : x ∈ A := by simpa [U] using hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hA
    rw [hs a]
  refine ⟨U ∪ U.image (fun x => s (f x)), ?_, ?_⟩
  · have hb := card_union_le U (U.image (fun x => s (f x)))
    have hc : (U.image (fun x => s (f x))).card ≤ U.card := card_image_le
    omega
  · intro x hx y h
    have h1 : x ∉ U := fun hu => hx (mem_union_left _ hu)
    have h2 : y ∉ U := by
      intro hy
      apply hx
      exact mem_union_right _ (mem_image.mpr ⟨y, hy, by rw [h, left x h1]⟩)
    calc
      y = s (f y) := (left y h2).symm
      _ = s (f x) := by rw [h]
      _ = x := left x h1

/-- Prefix edges E, all rows R, touched columns C only. Each chosen edge
is isolated at both endpoints even among *all* original edges. -/
theorem isolated (row : E → R) (col : E → C)
    (hr : Surjective row) (hc : Surjective col) :
    ∃ good : Finset E,
      Fintype.card R ≤ good.card + (Fintype.card E - Fintype.card R)
        + 2 * (Fintype.card E - Fintype.card C) ∧
      Fintype.card C ≤ good.card + 2 * (Fintype.card E - Fintype.card R)
        + (Fintype.card E - Fintype.card C) ∧
      ∀ x ∈ good, ∀ y, row y = row x ∨ col y = col x → y = x := by
  classical
  obtain ⟨A, hA, hRa⟩ := exceptions row hr
  obtain ⟨B, hB, hCb⟩ := exceptions col hc
  have hR := Fintype.card_le_of_surjective row hr
  have hC := Fintype.card_le_of_surjective col hc
  have hU := card_union_le A B
  let G := (univ : Finset E) \ (A ∪ B)
  have hG : G.card + (A ∪ B).card = Fintype.card E :=
    card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  refine ⟨G, by omega, by omega, ?_⟩
  intro x hx y h
  have hn := (mem_sdiff.mp hx).2
  rcases h with h | h
  · exact hRa x (fun ha => hn (mem_union_left _ ha)) y h
  · exact hCb x (fun hb => hn (mem_union_right _ hb)) y h

#print axioms isolated

/-- Label all reserved ideal rows and also, when needed, every old mixed
column with its entire capacity as demand. If row x uses column j instead
of g x, all other labels still fit injectively, without using j. -/
theorem smallest_fit {A B : Type} (a : A → ℕ) (cap : B → ℕ)
    (g : A → B) (hg : Injective g) (fit : ∀ x, a x ≤ cap (g x))
    (x : A) (j : B) (hj : a x ≤ cap j) (hle : cap j ≤ cap (g x)) :
    ∃ f : A → B, Injective f ∧ f x = j ∧ (∀ y, a y ≤ cap (f y)) ∧
      (∀ y, y ≠ x → f y ≠ j) ∧
      (∀ y, f y = g y ∨ f y = j ∨ f y = g x) := by
  classical
  let f := (Equiv.swap (g x) j) ∘ g
  have hInj : Injective f := (Equiv.swap _ _).injective.comp hg
  have hfx : f x = j := Equiv.swap_apply_left _ _
  refine ⟨f, hInj, hfx, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = x
    · rw [hy, hfx]
      exact hj
    by_cases h : g y = j
    · have ha := fit y
      rw [h] at ha
      change a y ≤ cap (Equiv.swap (g x) j (g y))
      rw [h, Equiv.swap_apply_right]
      exact ha.trans hle
    change a y ≤ cap (Equiv.swap (g x) j (g y))
    rw [Equiv.swap_apply_of_ne_of_ne (hg.ne hy) h]
    exact fit y
  · intro y hy he
    exact hy (hInj (he.trans hfx.symm))
  · intro y
    unfold f
    rw [comp_apply, Equiv.swap_apply_def]
    split
    · exact Or.inr (Or.inl rfl)
    split
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

/-- Count events where a smaller row evicts a larger ideal row. Event
times are distinct. The two local hypotheses 'descending' and 'maximal'
rule out a victim that is still in this group. A future row can only
leave the ideal set once. Thus the event-to-victim map is injective and
lands in the final nonideal set. -/
theorem count_evictions {A B : Type} [Fintype A]
    (now chosen : Finset B) (load : B → ℕ)
    (payer victim : A → B) (time : A → ℕ)
    (stop : ℕ) (bad : ℕ → Finset B)
    (distinct : Injective time) (early : ∀ x, time x < stop)
    (larger : ∀ x, load (payer x) < load (victim x))
    (descending : ∀ x, victim x ∈ chosen → load (victim x) ≤ load (payer x))
    (maximal : ∀ x, victim x ∈ now → victim x ∉ chosen →
      load (victim x) ≤ load (payer x))
    (clean : ∀ x, victim x ∉ bad (time x))
    (lost : ∀ x, victim x ∈ bad (time x + 1))
    (outside : ∀ t, t < stop → ∀ y, y ∉ now → y ∈ bad t → y ∈ bad (t+1)) :
    Injective victim ∧ Fintype.card A ≤ (bad stop).card := by
  classical
  have late (x : A) : victim x ∉ now := by
    intro hx
    by_cases h : victim x ∈ chosen
    · exact Nat.not_le_of_lt (larger x) (descending x h)
    · exact Nat.not_le_of_lt (larger x) (maximal x hx h)
  have stay (x : A) (t : ℕ) (h : time x < t) (ht : t ≤ stop) :
      victim x ∈ bad t := by
    induction t with
    | zero => omega
    | succ n ih =>
      by_cases he : time x = n
      · subst n
        exact lost x
      · exact outside n ht _ (late x) (ih (by omega) (by omega))
  have different (x y : A) (h : time x < time y) : victim x ≠ victim y := by
    intro he
    have hm := stay x (time y) h (early y).le
    rw [he] at hm
    exact clean y hm
  have hi : Injective victim := by
    intro x y he
    rcases lt_trichotomy (time x) (time y) with h | h | h
    · exact False.elim (different x y h he)
    · exact distinct h
    · exact False.elim (different y x h he.symm)
  have hs : (univ : Finset A).image victim ⊆ bad stop := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact stay x stop (early x) le_rfl
  have bound := card_le_card hs
  rw [card_image_of_injective _ hi, card_univ] at bound
  exact ⟨hi, bound⟩

#print axioms smallest_fit
#print axioms count_evictions

/-- The two inequalities (8) at q = 7, with ln 7 replaced by the smaller
rational 194591 / 100000 and all denominators cleared. Costs can be scaled
to natural numbers without changing the approximation guarantee. -/
theorem seven {cost opt fixed rows cols : ℕ}
    (pos : 0 < opt) (split : fixed + rows = opt)
    (greedy : cost + rows + cols ≤ 2 * opt)
    (first : 972955 * cost ≤ 1572955 * fixed + 8400000 * rows + 4200000 * cols)
    (second : 3308047 * cost ≤ 3608047 * fixed + 44100000 * (rows + cols)) :
    1000000 * cost < 1935423 * opt := by
  omega

/-- First inequality at q = 11 and second at q = 7. For ln 11 the lower
rational is 2397895 / 1000000. -/
theorem eleven_seven {cost opt fixed rows cols : ℕ}
    (pos : 0 < opt) (split : fixed + rows = opt)
    (greedy : cost + rows + cols ≤ 2 * opt)
    (first : 21581055 * cost ≤ 31581055 * fixed + 220000000 * rows + 110000000 * cols)
    (second : 3308047 * cost ≤ 3608047 * fixed + 44100000 * (rows + cols)) :
    1000000 * cost < 1933769 * opt := by
  omega

#print axioms seven
#print axioms eleven_seven
end Prefix
