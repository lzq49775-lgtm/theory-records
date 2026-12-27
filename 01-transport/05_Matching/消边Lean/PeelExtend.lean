import PeelChance
import PeelRun

/-! Reverse insertion of all certified batches, preserving exact marginals. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable {G : Model E V} {s t u : Finset E} {L : Law E} {e : E}

theorem Matching.extend (h : Matching G u) (hu : u ⊆ s) (hd : Disjoint u (hood G s e)) :
    Matching G (insert e u) := by
  have hfree (f : E) (hf : f ∈ u) : Disjoint (G.pts e) (G.pts f) := by
    apply disjoint_left.mpr
    intro v hv hvf
    exact disjoint_left.mp hd hf (mem_hood.mpr ⟨hu hf,v,hv,hvf⟩)
  intro a ha b hb hne
  rcases mem_insert.mp ha with ha | ha
  · subst a
    rcases mem_insert.mp hb with hb | hb
    · exact (hne hb.symm).elim
    · exact hfree _ hb
  rcases mem_insert.mp hb with hb | hb
  · subst b
    exact (hfree _ ha).symm
  exact h _ ha _ hb hne

theorem Assigned.extend (h : Assigned G t L) (ht : t ⊆ s) (he : e ∈ s) (hne : e ∉ t)
    (hm : ∑ f ∈ hood G s e, G.z f ≤ 2) :
    ∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 ∧ Assigned G (insert e t) (L.toss e (hood G s e) p) := by
  obtain ⟨p,hp,hp',heq⟩ := coin (div_nonneg (G.pos e) (by norm_num)) (h.available he hne hm)
  refine ⟨p,hp,hp',?_,toss_total h _ _ _,?_,?_,?_⟩
  · rintro (i|i) hi
    · exact mul_nonneg (sub_nonneg.mpr hp') (h.pos _ (inl_mem_disjSum.mp hi))
    exact mul_nonneg hp (h.pos _ (inr_mem_disjSum.mp hi))
  · rintro (i|i) hi
    · exact Subset.trans (h.sub i (inl_mem_disjSum.mp hi)) (subset_insert _ _)
    have hs := h.sub i (inr_mem_disjSum.mp hi)
    simp only [Law.toss,Sum.elim_inr]
    split
    · exact insert_subset (mem_insert_self _ _) (Subset.trans hs (subset_insert _ _))
    · exact Subset.trans hs (subset_insert _ _)
  · rintro (i|i) hi
    · exact h.match_ok _ (inl_mem_disjSum.mp hi)
    have hit := inr_mem_disjSum.mp hi
    have hs := h.match_ok _ hit
    simp only [Law.toss,Sum.elim_inr]
    split
    · exact hs.extend (Subset.trans (h.sub i hit) ht) (by assumption)
    exact hs
  · intro f hf
    by_cases hfe : f = e
    · subst f
      exact (toss_new h _ _ hne).trans heq
    exact (toss_old L _ _ hfe).trans (h.half f ((mem_insert.mp hf).resolve_left hfe))

theorem batch_extend (ht : t ⊆ s) (hm : ∀ e ∈ s \ t, ∑ f ∈ hood G s e, G.z f ≤ 2)
    (h : HasHalf G t) : HasHalf G s := by
  have aux (a : Finset E) (ha : a ⊆ s \ t) : HasHalf G (a ∪ t) := by
    induction a using Finset.induction_on with
    | empty => simpa using h
    | @insert e a he ih =>
      have he' := ha (mem_insert_self _ _)
      have ha' := Subset.trans (subset_insert e a) ha
      obtain ⟨L,hL⟩ := ih ha'
      have hsub : a ∪ t ⊆ s := union_subset (Subset.trans ha' sdiff_subset) ht
      have hn : e ∉ a ∪ t := by simp [he,(mem_sdiff.mp he').2]
      obtain ⟨p,_,_,hp⟩ := hL.extend hsub (mem_sdiff.mp he').1 hn (hm e he')
      rw [insert_union]
      exact ⟨_,hp⟩
  simpa only [sdiff_union_of_subset ht] using aux (s \ t) Subset.rfl

theorem OrderOK.extend {k : ℕ} (ho : OrderOK G k s t) (h : HasHalf G t) :
    HasHalf G s := by
  induction ho with
  | zero => exact h
  | cons hs hm _ ih => exact batch_extend hs hm (ih h)

end Peel
