import PeelCompress

/-! Introduce one nonnegative slack column per vertex. Entries on edges are
the original incidence and moment columns. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V] {r : ℕ}
variable (G : Model E V) (w : Fin r → E → ℚ)

def aug (t : Finset V) : (E ⊕ V) → (↥t ⊕ Fin r) → ℚ
  | Sum.inl e => column G w t e
  | Sum.inr v => fun j => match j with
    | Sum.inl u => if v = u.val then 1 else 0
    | Sum.inr _ => 0

def start (s : Finset E) : E ⊕ V → ℚ
  | Sum.inl e => G.z e
  | Sum.inr v => 1 - ∑ e ∈ star G s v, G.z e

omit [DecidableEq E] in
theorem aug_vertex (t : Finset V) (u : Finset (E ⊕ V)) (y : E ⊕ V → ℚ) (v : ↥t) :
    ∑ a ∈ u, y a * aug G w t a (Sum.inl v) =
    (∑ e ∈ star G u.toLeft v.val, y (Sum.inl e)) +
      if v.val ∈ u.toRight then y (Sum.inr v.val) else 0 := by
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp [aug,column,star,sum_filter]

omit [DecidableEq E] in
theorem aug_stat (t : Finset V) (u : Finset (E ⊕ V)) (y : E ⊕ V → ℚ) (j : Fin r) :
    ∑ a ∈ u, y a * aug G w t a (Sum.inr j) =
      ∑ e ∈ u.toLeft, y (Sum.inl e) * w j e := by
  rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp [aug,column]

omit [DecidableEq E] in
theorem start_vertex (s : Finset E) (t : Finset V) (v : ↥t) :
    ∑ a ∈ s.disjSum t, start G s a * aug G w t a (Sum.inl v) = 1 := by
  rw [aug_vertex]
  simp [start, v.property]

variable {G} {s : Finset E} {t : Finset V} {u : Finset (E ⊕ V)}

omit [DecidableEq E] in
theorem start_pos (hs : Feas G s) (t : Finset V) :
    ∀ a ∈ s.disjSum t, 0 ≤ start G s a := by
  intro a _
  rcases a with e | v
  · exact G.pos e
  · exact sub_nonneg.mpr (hs v)

omit [DecidableEq E] in
theorem aug_rank (h : LinearIndependent ℚ (fun a : ↥u => aug G w t a)) :
    Full G w u.toLeft t ∧ u.toLeft.card ≤ (t \ u.toRight).card + r := by
  let i (e : ↥u.toLeft) : ↥u := ⟨Sum.inl e.val,mem_toLeft.mp e.property⟩
  have hinj : Function.Injective i := by
    intro e f h
    apply Subtype.ext
    exact Sum.inl.inj (congrArg (fun a : ↥u => a.val) h)
  refine ⟨LinearIndependent.comp h i hinj,?_⟩
  have ha := h.fintype_card_le_finrank
  rw [Module.finrank_pi] at ha
  have hb : u.card ≤ t.card + r := by simpa using ha
  have hc := card_toLeft_add_card_toRight (u := u)
  have hd : t.card ≤ (t \ u.toRight).card + u.toRight.card := by
    have hsub : t ⊆ (t \ u.toRight) ∪ u.toRight := by
      intro v hv
      by_cases hh : v ∈ u.toRight
      · exact mem_union_right _ hh
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,hh⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- Read back a compressed model using zero outside the retained edge labels. -/
def rebuild (G : Model E V) {u : Finset (E ⊕ V)} (y : E ⊕ V → ℚ)
    (hy : ∀ a ∈ u, 0 ≤ y a) : Model E V where
  pts := G.pts
  rank := G.rank
  inhabited := G.inhabited
  z e := if e ∈ u.toLeft then y (Sum.inl e) else 0
  pos e := by
    split
    · exact hy _ (mem_toLeft.mp (by assumption))
    · exact le_rfl

theorem rebuilt_sum (G : Model E V) {y : E ⊕ V → ℚ} (hy : ∀ a ∈ u, 0 ≤ y a) (v : V) :
    ∑ e ∈ star (rebuild G y hy) u.toLeft v, (rebuild G y hy).z e =
      ∑ e ∈ star G u.toLeft v, y (Sum.inl e) := by
  exact sum_congr rfl fun e he => if_pos (mem_star.mp he).1

omit [DecidableEq V] in
theorem rebuilt_stat (G : Model E V) {y : E ⊕ V → ℚ} (hy : ∀ a ∈ u, 0 ≤ y a) (j : Fin r) :
    ∑ e ∈ u.toLeft, (rebuild G y hy).z e * w j e =
      ∑ e ∈ u.toLeft, y (Sum.inl e) * w j e := by
  exact sum_congr rfl fun e he => congrArg (fun q => q * w j e) (if_pos he)

end Peel
