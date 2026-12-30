import PeelJoin
import PeelLocal

/-! Give one variable to each core component and one to each other edge. -/
open Finset
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V] {G : Peel.Model E V}
  {a b s : Finset E} {d : ℕ} {key : E → E}

structure Partition (G : Peel.Model E V) (a : Finset E) (d : ℕ) (key : E → E) : Prop where
  inside : ∀ e ∈ a, key e ∈ a
  outside : ∀ e, e ∉ a → key e = e
  small : ∀ i, (a.filter fun e => key e = i).card ≤ d
  same : ∀ e ∈ a, ∀ f ∈ Peel.hood G a e, key f = key e

theorem partition (h : Peel.SmallCore G a d) : ∃ key, Partition G a d key := by
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    by_cases hs : a.Nonempty
    · obtain ⟨e,he⟩ := hs
      obtain ⟨b,heb,hb,hc⟩ := h e he
      have hlt : a \ b ⊂ a := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨e,he,fun hm => (mem_sdiff.mp hm).2 heb⟩
      obtain ⟨k,hk⟩ := ih _ hlt (h.sub sdiff_subset)
      let K (f : E) := if f ∈ b then e else k f
      refine ⟨K,?_,?_,?_,?_⟩
      · intro f hf
        unfold K
        split
        · exact he
        · exact (mem_sdiff.mp (hk.inside f (mem_sdiff.mpr ⟨hf,by assumption⟩))).1
      · intro f hf
        have hn : f ∉ b := fun hh => hf (hb.1 hh)
        have hu : f ∉ a \ b := fun hh => hf (mem_sdiff.mp hh).1
        simp [K,hn,hk.outside f hu]
      · intro i
        by_cases hi : i = e
        · subst i
          refine (card_le_card ?_).trans hc
          intro f hf
          obtain ⟨hf,hfe⟩ := mem_filter.mp hf
          by_contra hn
          have hne := (mem_sdiff.mp (hk.inside f (mem_sdiff.mpr ⟨hf,hn⟩))).2
          simp only [K,if_neg hn] at hfe
          exact hne (hfe.symm ▸ heb)
        refine (card_le_card ?_).trans (hk.small i)
        intro f hf
        obtain ⟨hf,hfi⟩ := mem_filter.mp hf
        have hn : f ∉ b := fun h => hi (by simpa [K,h] using hfi.symm)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hf,hn⟩,by simpa [K,hn] using hfi⟩
      intro f hf g hg
      have hgf := Peel.mem_hood.mp hg
      by_cases hfb : f ∈ b
      · have hgb := hb.2 f hfb hg
        simp [K,hfb,hgb]
      have hgb : g ∉ b := by
        intro hh
        obtain ⟨v,hvf,hvg⟩ := hgf.2
        exact hfb (hb.2 g hh (Peel.mem_hood.mpr ⟨hf,v,hvg,hvf⟩))
      have ht := hk.same f (mem_sdiff.mpr ⟨hf,hfb⟩) g
        (Peel.mem_hood.mpr ⟨mem_sdiff.mpr ⟨hgf.1,hgb⟩,hgf.2⟩)
      simpa only [K,if_neg hfb,if_neg hgb] using ht
    have ha := not_nonempty_iff_eq_empty.mp hs
    subst a
    exact ⟨id,by simp,by simp,by simp,by simp⟩

theorem Partition.unique (h : Partition G a d key) {e f : E} (he : e ∉ a)
    (hf : key f = e) : f = e := by
  by_cases ha : f ∈ a
  · exact (he (hf ▸ h.inside f ha)).elim
  exact (h.outside f ha).symm.trans hf

theorem Partition.fibers (h : Partition G a d key) (hd : 1 ≤ d) (s : Finset E) (i : E) :
    (s.filter fun e => key e = i).card ≤ d := by
  by_cases hi : i ∈ a
  · refine (card_le_card ?_).trans (h.small i)
    intro e he
    have heq := (mem_filter.mp he).2
    have ha : e ∈ a := by
      by_contra hn
      exact hn (((h.outside e hn).symm.trans heq).symm ▸ hi)
    exact mem_filter.mpr ⟨ha,heq⟩
  have hu : (s.filter fun e => key e = i) ⊆ {i} :=
    fun _ he => mem_singleton.mpr (h.unique hi (mem_filter.mp he).2)
  exact (card_le_card hu).trans (by simpa using hd)

end Fixing
