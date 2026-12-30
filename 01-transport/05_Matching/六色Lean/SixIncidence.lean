import SixGraph
import PeelChance
import Mathlib.Data.Finset.Prod

/-! Counting incidences in rank-three supports, with edge labels retained. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable {G : Model E V} {C S : Finset E} {e f : E} {v : V}

omit [DecidableEq E] in
theorem incidence_exchange (G : Model E V) (C : Finset E) (t : Finset V) :
    ∑ v ∈ t, (star G C v).card = ∑ f ∈ C, (t ∩ G.pts f).card := by
  simp_rw [star, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_filter]
  have he : (t.filter fun v => v ∈ G.pts e) = t ∩ G.pts e := by ext; simp
  rw [he]

def Clash (G : Model E V) (e f : E) := e ≠ f ∧ (G.pts e ∩ G.pts f).Nonempty

omit [DecidableEq E] in
theorem clash_sym (G : Model E V) : Symmetric (Clash G) := by
  intro e f h
  exact ⟨Ne.symm h.1,by rw [inter_comm]; exact h.2⟩

omit [DecidableEq E] in
theorem clash_no (G : Model E V) : Irreflexive (Clash G) :=
  fun _ h => h.1 rfl

theorem star_without (he : e ∈ C) (hv : v ∈ G.pts e) :
    (star G (C.erase e) v).card = (star G C v).card - 1 := by
  have h : star G (C.erase e) v = (star G C v).erase e := by
    ext i
    simp only [mem_star,mem_erase,and_assoc]
  rw [h,card_erase_of_mem (mem_star.mpr ⟨he,hv⟩)]

theorem few_other (hd : ∀ v, (star G C v).card ≤ 3) (he : e ∈ C)
    (hv : v ∈ G.pts e) : (star G (C.erase e) v).card ≤ 2 := by
  rw [star_without he hv]
  have := hd v
  omega

theorem count_others (hd : ∀ v, (star G C v).card ≤ 3) (he : e ∈ C) :
    ∑ v ∈ G.pts e, (star G (C.erase e) v).card ≤ (G.pts e).card * 2 := by
  calc
    _ ≤ ∑ _v ∈ G.pts e, (2 : ℕ) := sum_le_sum fun _ hv => few_other hd he hv
    _ = _ := by simp

theorem clash_degree (hd : ∀ v, (star G C v).card ≤ 3) (he : e ∈ C) :
    (Six.nb (Clash G) C e).card ≤ 6 := by
  have sub : Six.nb (Clash G) C e ⊆ (G.pts e).biUnion (star G (C.erase e)) := by
    intro f hf
    obtain ⟨hf',hne,v,hv⟩ := Six.mem_nb.mp hf
    obtain ⟨he',hf''⟩ := mem_inter.mp hv
    exact mem_biUnion.mpr ⟨v,he',mem_star.mpr ⟨mem_erase.mpr ⟨Ne.symm hne,hf'⟩,hf''⟩⟩
  have hb := (card_le_card sub).trans (card_biUnion_le.trans (count_others hd he))
  have := G.rank e
  omega

structure Seven (G : Model E V) (C : Finset E) : Prop where
  size : C.card = 7
  deg : ∀ v, (star G C v).card ≤ 3
  meet : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → Clash G e f

theorem Seven.full (h : Seven G C) (he : e ∈ C) :
    (G.pts e).card = 3 ∧
    (∀ v ∈ G.pts e, (star G C v).card = 3) ∧
    ∀ f ∈ C, f ≠ e → (G.pts e ∩ G.pts f).card = 1 := by
  have hl (f) (hf : f ∈ C.erase e) : 1 ≤ (G.pts e ∩ G.pts f).card := by
    obtain ⟨hne,hf'⟩ := mem_erase.mp hf
    exact card_pos.mpr (h.meet e he f hf' (Ne.symm hne)).2
  have hr (v) (hv : v ∈ G.pts e) := few_other h.deg he hv
  have hlo := sum_le_sum hl
  have hhi := sum_le_sum hr
  have hm := incidence_exchange G (C.erase e) (G.pts e)
  have hdeg := G.rank e
  have hcnt : ∑ _ ∈ C.erase e, (1 : ℕ) = 6 := by
    simp [card_erase_of_mem he, h.size]
  have hcap : ∑ _ ∈ G.pts e, (2 : ℕ) = (G.pts e).card * 2 := by simp
  refine ⟨by omega, ?_, ?_⟩
  · intro v hv
    have hh := (sum_eq_sum_iff_of_le hr).mp (by omega) v hv
    rw [star_without he hv] at hh
    omega
  · intro f hf hne
    exact ((sum_eq_sum_iff_of_le hl).mp (by omega) f (mem_erase.mpr ⟨hne,hf⟩)).symm

end Peel
