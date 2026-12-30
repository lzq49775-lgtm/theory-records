import FixSupport
import FixAffine

/-! Construct the variable coloring and freeze every class while preserving all moments. -/
open Finset
namespace Fixing
variable {E I A : Type} [DecidableEq I] {s : Finset E} {read : E → Finset I}
variable {R T r : ℕ}

def affected (s : Finset E) (read : E → Finset I) (i : I) :=
  s.filter fun e => i ∈ read e

def neighbors (s : Finset E) (read : E → Finset I) (i : I) :=
  (affected s read i).biUnion read

theorem neighbors_iff (i j : I) :
    j ∈ neighbors s read i ↔ ∃ e ∈ s, i ∈ read e ∧ j ∈ read e := by
  simp [neighbors,affected,and_assoc]

theorem paint_aux (hR : ∀ e ∈ s, (read e).card ≤ R)
    (hT : ∀ i, (affected s read i).card ≤ T) (hp : 0 < T*R) (U : Finset I) :
    ∃ c : I → Fin (T*R), ∀ i ∈ U, ∀ j ∈ U, j ∈ neighbors s read i → j ≠ i → c j ≠ c i := by
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hp⟩,by simp⟩
  | @insert x U hx ih =>
    obtain ⟨c,hc⟩ := ih
    let N := neighbors s read x
    have hcard : N.card ≤ T*R :=
      (card_biUnion_le_card_mul (affected s read x) read R (fun e he =>
        hR e (mem_filter.mp he).1)).trans (Nat.mul_le_mul_right _ (hT x))
    have hlt : (N.erase x).card < T*R := by
      by_cases hem : N.Nonempty
      · obtain ⟨j,hj⟩ := hem
        obtain ⟨e,he,hx,_⟩ := (neighbors_iff _ _).mp hj
        have hmem : x ∈ N := (neighbors_iff _ _).mpr ⟨e,he,hx,hx⟩
        exact (card_lt_card (erase_ssubset hmem)).trans_le hcard
      simpa [not_nonempty_iff_eq_empty.mp hem] using hp
    have hex : ∃ i : Fin (T*R), i ∉ (N.erase x).image c := by
      by_contra! hn
      have h := card_le_card (show univ ⊆ (N.erase x).image c from fun i _ => hn i)
      rw [card_univ,Fintype.card_fin] at h
      exact (not_le_of_gt hlt) (h.trans card_image_le)
    obtain ⟨a,ha⟩ := hex
    refine ⟨fun i => if i = x then a else c i,?_⟩
    intro i hi j hj hji hne
    by_cases hix : i = x
    · subst i
      simp only [if_neg hne,if_true]
      exact fun heq => ha (mem_image.mpr ⟨j,mem_erase.mpr ⟨hne,hji⟩,heq⟩)
    by_cases hjx : j = x
    · subst j
      simp only [if_neg hix,if_true]
      obtain ⟨e,he,hi',hx'⟩ := (neighbors_iff _ _).mp hji
      have hiN : i ∈ N := (neighbors_iff _ _).mpr ⟨e,he,hx',hi'⟩
      exact fun heq => ha (mem_image.mpr ⟨i,mem_erase.mpr ⟨hix,hiN⟩,heq.symm⟩)
    simp only [if_neg hix,if_neg hjx]
    exact hc i ((mem_insert.mp hi).resolve_left hix) j ((mem_insert.mp hj).resolve_left hjx) hji hne

variable [Fintype I] [Fintype A] [DecidableEq A]

theorem paint (hR : ∀ e ∈ s, (read e).card ≤ R)
    (hT : ∀ i, (affected s read i).card ≤ T) (hp : 0 < T*R) :
    ∃ c : I → Fin (T*R), ∀ a, ∀ e ∈ s, Alone (univ.filter fun i => c i = a) (read e) := by
  obtain ⟨c,hc⟩ := paint_aux hR hT hp univ
  refine ⟨c,?_⟩
  intro a e he i hi hir j hj hjr
  by_contra hn
  exact hc j (mem_univ _) i (mem_univ _) ((neighbors_iff _ _).mpr ⟨e,he,hjr,hir⟩) hn
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

variable {p : I → A → ℚ} {F : E → (I → A) → ℚ}

theorem freeze {m : ℕ} (hp : Good p) (w : Fin r → E → ℚ)
    (hread : ∀ e ∈ s, Reads (F e) (read e))
    (c : I → Fin m) (hc : ∀ a, ∀ e ∈ s, Alone (univ.filter fun i => c i = a) (read e))
    (D : Finset (Fin m)) :
    ∃ q : I → A → ℚ, Good q ∧ (∀ j, moment q s F (w j) = moment p s F (w j)) ∧
      ∃ B : Finset I, B.card ≤ D.card * r ∧ ∀ i, c i ∈ D → i ∉ B → PureAt q i := by
  induction D using Finset.induction_on with
  | empty => exact ⟨p,hp,fun _ => rfl,∅,by simp,by simp⟩
  | @insert a D ha ih =>
    obtain ⟨q,hq,hm,B,hB,hpure⟩ := ih
    let C := univ.filter fun i => c i = a
    let W := fun j => table q s F read (w j)
    obtain ⟨q',hq',hout,hkeep,B',_,hB',hpure'⟩ := single_class hq C W
    refine ⟨q',hq',?_,B ∪ B',?_,?_⟩
    · intro j
      have hlin := linearize hq hq' s F read (w j) hread (hc a) hout
      have hh := hkeep j
      unfold W at hh
      rw [hh,sub_self] at hlin
      exact (sub_eq_zero.mp hlin).trans (hm j)
    · rw [card_insert_of_not_mem ha,Nat.succ_mul]
      exact (card_union_le B B').trans (Nat.add_le_add hB hB')
    intro i hi hn
    have hni : i ∉ B := fun h => hn (mem_union_left _ h)
    have hni' : i ∉ B' := fun h => hn (mem_union_right _ h)
    rcases mem_insert.mp hi with heq | hD
    · exact hpure' i (mem_filter.mpr ⟨mem_univ _,heq⟩) hni'
    have hiC : i ∉ C := fun h => ha ((mem_filter.mp h).2 ▸ hD)
    unfold PureAt
    rw [hout i hiC]
    exact hpure i hD hni

theorem all_classes (hp : Good p) (w : Fin r → E → ℚ)
    (hread : ∀ e ∈ s, Reads (F e) (read e)) (hR : ∀ e ∈ s, (read e).card ≤ R)
    (hT : ∀ i, (affected s read i).card ≤ T) (hpos : 0 < T*R) :
    ∃ q : I → A → ℚ, Good q ∧ (∀ j, moment q s F (w j) = moment p s F (w j)) ∧
      ∃ B : Finset I, B.card ≤ T*R*r ∧ ∀ i, i ∉ B → PureAt q i := by
  obtain ⟨c,hc⟩ := paint hR hT hpos
  obtain ⟨q,hq,hm,B,hB,hbp⟩ := freeze hp w hread c hc univ
  rw [card_univ,Fintype.card_fin] at hB
  exact ⟨q,hq,hm,B,hB,fun i => hbp i (mem_univ _)⟩

end Fixing
