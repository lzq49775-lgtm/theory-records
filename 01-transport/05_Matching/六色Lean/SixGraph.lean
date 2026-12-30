import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

/-! Six colors with a finite separator argument. The graph need not be connected. -/
open Finset
noncomputable section
namespace Six
variable {E : Type} {R : E → E → Prop} {s t : Finset E} {x u v : E}

def nb (R : E → E → Prop) (s : Finset E) (x : E) : Finset E := by
  classical
  exact s.filter (R x)

theorem mem_nb : x ∈ nb R s u ↔ x ∈ s ∧ R u x := by
  classical
  exact mem_filter

theorem nb_mono (h : s ⊆ t) (R : E → E → Prop) (x : E) : nb R s x ⊆ nb R t x :=
  fun _ h' => mem_nb.mpr ⟨h (mem_nb.mp h').1, (mem_nb.mp h').2⟩

def Proper (R : E → E → Prop) (s : Finset E) (c : E → Fin 6) :=
  ∀ a ∈ s, ∀ b ∈ s, R a b → c a ≠ c b

theorem Proper.sub {c : E → Fin 6} (hc : Proper R t c) (h : s ⊆ t) : Proper R s c :=
  fun a ha b hb => hc a (h ha) b (h hb)

theorem unused {a : Finset (Fin 6)} (h : a.card < 6) : ∃ i, i ∉ a := by
  by_contra! hh
  have hn := card_le_card (show univ ⊆ a from fun i _ => hh i)
  rw [card_univ,Fintype.card_fin] at hn
  omega

variable [DecidableEq E]

theorem recolor (hs : Symmetric R) (hn : Irreflexive R) {c : E → Fin 6}
    (hc : Proper R (s.erase x) c) (i : Fin 6) (hi : i ∉ (nb R s x).image c) :
    ∃ c' : E → Fin 6, Proper R s c' ∧ c' x = i ∧ ∀ a, a ≠ x → c' a = c a := by
  refine ⟨fun a => if a = x then i else c a, ?_, by simp, fun a h => if_neg h⟩
  intro a ha b hb hr
  by_cases ax : a = x
  · subst a
    have bx : b ≠ x := by rintro rfl; exact hn b hr
    simp only [if_pos rfl, if_neg bx]
    exact fun he => hi (mem_image.mpr ⟨b, mem_nb.mpr ⟨hb,hr⟩, he.symm⟩)
  by_cases bx : b = x
  · subst b
    simp only [if_pos rfl, if_neg ax]
    exact fun he => hi (mem_image.mpr ⟨a, mem_nb.mpr ⟨ha,hs hr⟩, he⟩)
  simp only [if_neg ax,if_neg bx]
  exact hc a (mem_erase.mpr ⟨ax,ha⟩) b (mem_erase.mpr ⟨bx,hb⟩) hr

theorem extend (hs : Symmetric R) (hn : Irreflexive R) {c : E → Fin 6}
    (hc : Proper R (s.erase x) c) (hi : ((nb R s x).image c).card < 6) :
    ∃ c' : E → Fin 6, Proper R s c' ∧ ∀ a, a ≠ x → c' a = c a := by
  obtain ⟨i,h⟩ := unused hi
  obtain ⟨c',hc',_,ha⟩ := recolor hs hn hc i h
  exact ⟨c',hc',ha⟩

theorem split_colors (hs : Symmetric R) (hn : Irreflexive R) {c : E → Fin 6}
    (hc : Proper R s c) (huv : u ≠ v) (h : (nb R s u).card ≤ 4) :
    ∃ c' : E → Fin 6, Proper R s c' ∧ c' u ≠ c' v := by
  have ht : (insert (c v) ((nb R s u).image c)).card < 6 := by
    have hi := card_insert_le (c v) ((nb R s u).image c)
    have hj : ((nb R s u).image c).card ≤ (nb R s u).card := card_image_le
    omega
  obtain ⟨i,hi⟩ := unused ht
  obtain ⟨di,fi⟩ := not_or.mp (mt mem_insert.mpr hi)
  obtain ⟨c',hc',hu,hv⟩ := recolor hs hn (hc.sub (erase_subset u s)) i fi
  exact ⟨c',hc',by rwa [hu,hv v (Ne.symm huv)]⟩

theorem join_colors (hs : Symmetric R) (hn : Irreflexive R) {c : E → Fin 6}
    (hc : Proper R s c) (huv : u ≠ v) (huv' : ¬ R u v)
    (hu : (nb R s u).card ≤ 2) (hv : (nb R s v).card ≤ 2) :
    ∃ c' : E → Fin 6, Proper R s c' ∧ c' u = c' v := by
  have ht : (((nb R s u) ∪ nb R s v).image c).card < 6 := by
    refine lt_of_le_of_lt card_image_le ?_
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨i,hi⟩ := unused ht
  have h₁ : i ∉ (nb R s u).image c := by
    intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact hi (mem_image.mpr ⟨x,mem_union_left _ hx,rfl⟩)
  obtain ⟨c₁,hc₁,hu₁,hv₁⟩ := recolor hs hn (hc.sub (erase_subset u s)) i h₁
  have h₂ : i ∉ (nb R s v).image c₁ := by
    intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hxu : x ≠ u := by
      rintro rfl
      exact huv' (hs (mem_nb.mp hx).2)
    exact hi (mem_image.mpr ⟨x,mem_union_right _ hx,(hv₁ x hxu).symm⟩)
  obtain ⟨c₂,hc₂,hv₂,hu₂⟩ := recolor hs hn (hc₁.sub (erase_subset v s)) i h₂
  exact ⟨c₂,hc₂,by rw [hu₂ u huv, hu₁,hv₂]⟩

omit [DecidableEq E] in
theorem align {c f : E → Fin 6} (hu : c u ≠ c v) (hv : f u ≠ f v)
    (hf : Proper R t f) : ∃ g, Proper R t g ∧ g u = c u ∧ g v = c v := by
  let a := Equiv.swap (f u) (c u)
  let b := Equiv.swap (a (f v)) (c v)
  have h₁ : a (f u) = c u := Equiv.swap_apply_left _ _
  have h₂ : c u ≠ a (f v) := by
    rw [← h₁]
    exact fun h => hv (a.injective h)
  refine ⟨fun x => b (a (f x)),?_,?_,Equiv.swap_apply_left _ _⟩
  · exact fun i hi j hj hr he => hf i hi j hj hr (a.injective (b.injective he))
  · change b (a (f u)) = c u
    rw [h₁]
    exact Equiv.swap_apply_of_ne_of_ne h₂ hu

theorem paste {c f : E → Fin 6} {S A B : Finset E} (hc : Proper R A c)
    (hf : Proper R B f) (he : ∀ a ∈ A, a ∈ B → c a = f a)
    (cover : ∀ a ∈ S, ∀ b ∈ S, R a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)) :
    ∃ g, Proper R S g := by
  let g : E → Fin 6 := fun x => if x ∈ A then c x else f x
  have e₁ (x : E) (h : x ∈ A) : g x = c x := if_pos h
  have e₂ (x : E) (h : x ∈ B) : g x = f x := by
    by_cases hx : x ∈ A
    · rw [e₁ x hx, he x hx h]
    · exact if_neg hx
  refine ⟨g,?_⟩
  intro a ha b hb hr
  rcases cover a ha b hb hr with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · rw [e₁ a ha',e₁ b hb']
    exact hc a ha' b hb' hr
  · rw [e₂ a ha',e₂ b hb']
    exact hf a ha' b hb' hr

/-- If two nonadjacent vertices must have different colors on one side,
one of them has at least three neighbors there, leaving at most three on
the other side. That endpoint can be recolored freely on the other side. -/
theorem force_pair (hs : Symmetric R) (hn : Irreflexive R) {A B : Finset E}
    (huv : u ≠ v) (hno : ¬R u v)
    (hc : ∃ c, Proper R A c) (hf : ∃ f, Proper R B f)
    (hbad : ¬ ∃ c, Proper R A c ∧ c u = c v)
    (hu : (nb R A u).card + (nb R B u).card ≤ 6)
    (hv : (nb R A v).card + (nb R B v).card ≤ 6) :
    ∃ f, Proper R B f ∧ f u ≠ f v := by
  obtain ⟨c,hc⟩ := hc
  obtain ⟨f,hf⟩ := hf
  by_cases h₁ : (nb R B u).card ≤ 4
  · exact split_colors hs hn hf huv h₁
  by_cases h₂ : (nb R B v).card ≤ 4
  · obtain ⟨g,hg,hg'⟩ := split_colors hs hn hf (Ne.symm huv) h₂
    exact ⟨g,hg,Ne.symm hg'⟩
  exact False.elim (hbad (join_colors hs hn hc huv hno (by omega) (by omega)))

end Six
end
