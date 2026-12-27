import PeelRun

/-! Local growth and packing, with all distances measured before deleting centers. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable (G : Model E V)

def ball (s : Finset E) (e : E) : ℕ → Finset E
  | 0 => {e}
  | n+1 => (ball s e n).biUnion (hood G s)

def ClosedIn (s a : Finset E) : Prop :=
  a ⊆ s ∧ ∀ e ∈ a, hood G s e ⊆ a

def SmallCore (s : Finset E) (d : ℕ) : Prop :=
  ∀ e ∈ s, ∃ a, e ∈ a ∧ ClosedIn G s a ∧ a.card ≤ d

variable {G} {s t : Finset E} {e f : E} {k d : ℕ}

theorem ball_sub (G : Model E V) (he : e ∈ s) (k : ℕ) : ball G s e k ⊆ s := by
  cases k with
  | zero => exact singleton_subset_iff.mpr he
  | succ k =>
    intro f hf
    obtain ⟨_,_,hm⟩ := mem_biUnion.mp hf
    exact (mem_hood.mp hm).1

theorem ball_grows (G : Model E V) (he : e ∈ s) (k : ℕ) :
    ball G s e k ⊆ ball G s e (k+1) := by
  intro f hf
  exact mem_biUnion.mpr ⟨f,hf,mem_self G (ball_sub G he k hf)⟩

theorem center_mem (G : Model E V) (he : e ∈ s) (k : ℕ) : e ∈ ball G s e k := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih => exact ball_grows G he k ih

/-- A ball with at most d edges has already met a closed set containing its center. -/
theorem closed_or_large (G : Model E V) (he : e ∈ s) (d : ℕ) :
    (∃ a, e ∈ a ∧ ClosedIn G s a ∧ a.card ≤ d) ∨ d < (ball G s e d).card := by
  induction d with
  | zero => right; simp [ball]
  | succ d ih =>
    rcases ih with ⟨a,hea,ha,hc⟩ | h
    · exact Or.inl ⟨a,hea,ha,Nat.le_succ_of_le hc⟩
    by_cases hlarge : d+1 < (ball G s e (d+1)).card
    · exact Or.inr hlarge
    have hg := ball_grows G he d
    have hle : ball G s e (d+1) ⊆ ball G s e d := by
      by_contra hn
      have hh := card_lt_card (show ball G s e d ⊂ ball G s e (d+1) from ⟨hg,hn⟩)
      omega
    left
    refine ⟨ball G s e d,center_mem G he d,⟨ball_sub G he d,?_⟩,?_⟩
    · intro f hf g hg
      exact hle (mem_biUnion.mpr ⟨f,hf,hg⟩)
    · exact (card_le_card hg).trans (le_of_not_gt hlarge)

theorem ClosedIn.restrict {a : Finset E} (ha : ClosedIn G s a) (ht : t ⊆ s) :
    ClosedIn G t (t ∩ a) := by
  refine ⟨inter_subset_left,fun e he f hf => ?_⟩
  exact mem_inter.mpr ⟨(mem_hood.mp hf).1,ha.2 e (mem_inter.mp he).2 (hood_mon G ht e hf)⟩

/-- A maximal disjoint family of large balls meets every large ball. -/
theorem packing (G : Model E V) (s : Finset E) (d : ℕ) :
    ∃ c ⊆ s, (d+1)*c.card ≤ s.card ∧
      ∀ e ∈ s, d < (ball G s e d).card →
        ∃ f ∈ c, ∃ x ∈ ball G s e d, x ∈ ball G s f d := by
  classical
  let b (e : E) := ball G s e d
  let p (u : Finset E) := (∀ e ∈ u, d < (b e).card) ∧ (u : Set E).PairwiseDisjoint b
  let fam := s.powerset.filter p
  have hem : ∅ ∈ fam := by simp [fam,p]
  obtain ⟨c,hc,hm⟩ := exists_max_image fam card ⟨∅,hem⟩
  obtain ⟨hcs,hl,hp⟩ := mem_filter.mp hc
  have hsub := mem_powerset.mp hcs
  refine ⟨c,hsub,?_,?_⟩
  · have hcu : c.biUnion b ⊆ s := by
      intro x hx
      obtain ⟨f,hf,hx⟩ := mem_biUnion.mp hx
      exact ball_sub G (hsub hf) d hx
    calc
      (d+1)*c.card = ∑ _ ∈ c, (d+1) := by simp [mul_comm]
      _ ≤ ∑ f ∈ c, (b f).card := sum_le_sum hl
      _ = (c.biUnion b).card := (card_biUnion hp).symm
      _ ≤ s.card := card_le_card hcu
  · intro e he hlarge
    by_contra hn
    have hd : ∀ f ∈ c, Disjoint (b e) (b f) := by
      intro f hf
      by_contra hh
      exact hn ⟨f,hf,not_disjoint_iff.mp hh⟩
    have hec : e ∉ c := by
      intro hec
      exact disjoint_left.mp (hd e hec) (center_mem G he d) (center_mem G he d)
    have hi : insert e c ∈ fam := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hsub),?_,?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact hlarge
        · exact hl f hf
      · intro f hf g hg hne
        rcases mem_insert.mp hf with hfe | hfc
        · subst f
          rcases mem_insert.mp hg with hge | hgc
          · exact (hne hge.symm).elim
          · exact hd g hgc
        · rcases mem_insert.mp hg with hge | hgc
          · subst g
            exact (hd f hfc).symm
          · exact hp hfc hgc hne
    have hcard := hm _ hi
    rw [card_insert_of_not_mem hec] at hcard
    omega

/-- Survival forces all original neighbors to have survived two rounds earlier. -/
theorem back_two (hdeg : ∀ v, (star G s v).card ≤ 3) (ht : t ⊆ s)
    (he : e ∈ run G t (k+2)) (hf : f ∈ hood G s e) : f ∈ run G t k := by
  obtain ⟨hf,v,hve,hvf⟩ := mem_hood.mp hf
  by_contra hn
  have hsub := star_mon G (Subset.trans (run_sub G t k) ht) v
  have hlt := card_lt_card ((ssubset_iff_of_subset hsub).mpr
    ⟨f,mem_star.mpr ⟨hf,hvf⟩,fun h => hn (mem_star.mp h).1⟩)
  have hz := two_rounds G (run G t k) v (by have := hdeg v; omega)
  have hm : e ∈ star G (step G (step G (run G t k))) v := mem_star.mpr ⟨he,hve⟩
  rw [hz] at hm
  simp at hm

theorem back_ball (hdeg : ∀ v, (star G s v).card ≤ 3) (ht : t ⊆ s) (he : e ∈ s)
    (hf : f ∈ ball G s e d) (k : ℕ) :
    (e ∈ run G t (k+2*d) → f ∈ run G t k) ∧
    (f ∈ run G t (k+2*d) → e ∈ run G t k) := by
  induction d generalizing f k with
  | zero =>
    have : f = e := mem_singleton.mp hf
    simp [this]
  | succ d ih =>
    obtain ⟨x,hx,hf⟩ := mem_biUnion.mp hf
    have hrev : x ∈ hood G s f := by
      obtain ⟨v,hvx,hvf⟩ := (mem_hood.mp hf).2
      exact mem_hood.mpr ⟨ball_sub G he d hx,v,hvf,hvx⟩
    constructor
    · intro ha
      rw [show k+2*(d+1) = k+2+2*d by omega] at ha
      exact back_two hdeg ht ((ih hx (k+2)).1 ha) hf
    · intro ha
      rw [show k+2*(d+1) = k+2*d+2 by omega] at ha
      exact (ih hx k).2 (back_two hdeg ht ha hrev)

/-- Delete at most |s|/(d+1) centers, then batch-peel all large components. -/
theorem residual_core (hdeg : ∀ v, (star G s v).card ≤ 3) (d : ℕ) :
    ∃ c ⊆ s, (d+1)*c.card ≤ s.card ∧ SmallCore G (run G (s \ c) (4*d)) d := by
  obtain ⟨c,hc,hcost,hcov⟩ := packing G s d
  refine ⟨c,hc,hcost,?_⟩
  let t := s \ c
  have ht : t ⊆ s := sdiff_subset
  have hr := Subset.trans (run_sub G t (4*d)) ht
  intro e he
  have hes := hr he
  rcases closed_or_large G hes d with ⟨a,hea,ha,hcard⟩ | h
  · exact ⟨_,mem_inter.mpr ⟨he,hea⟩,ha.restrict hr,(card_le_card inter_subset_right).trans hcard⟩
  obtain ⟨f,hf,x,hxe,hxf⟩ := hcov e hes h
  have he' : e ∈ run G t (2*d+2*d) := by rw [show 2*d+2*d = 4*d by omega]; exact he
  have hx := (back_ball hdeg ht hes hxe (2*d)).1 he'
  have hf' : f ∈ run G t 0 :=
    (back_ball hdeg ht (hc hf) hxf 0).2 (by rw [zero_add]; exact hx)
  exact ((mem_sdiff.mp hf').2 hf).elim

end Peel
