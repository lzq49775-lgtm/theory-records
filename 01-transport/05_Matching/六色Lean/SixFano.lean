import SixIncidence
import SixBrooks

/-! Excluding a seven-clique by counting mixed vertex pairs. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable {G : Model E V} {C S : Finset E} {e f : E} {v : V}

theorem Seven.vertices (h : Seven G C) : (verts G C).card = 7 := by
  have hi := incidence_exchange G C (verts G C)
  have hl : ∑ v ∈ verts G C, (star G C v).card = (verts G C).card * 3 := by
    calc
      _ = ∑ _ ∈ verts G C, (3 : ℕ) := by
        refine sum_congr rfl fun v hv => ?_
        obtain ⟨e,he,hv'⟩ := mem_biUnion.mp hv
        exact (h.full he).2.1 v hv'
      _ = _ := by simp
  have hr : ∑ e ∈ C, (verts G C ∩ G.pts e).card = 21 := by
    calc
      _ = ∑ _ ∈ C, (3 : ℕ) := by
        refine sum_congr rfl fun e he => ?_
        have sub : G.pts e ⊆ verts G C := fun v hv => mem_biUnion.mpr ⟨e,he,hv⟩
        rw [inter_eq_right.mpr sub, (h.full he).1]
      _ = _ := by simp [h.size]
  omega

def Mixed (G : Model E V) (S : Finset E) :=
  ∃ col : V → Bool, ∀ e ∈ S,
    (∃ v ∈ G.pts e, col v = true) ∧ (∃ v ∈ G.pts e, col v = false)

def crossPairs (col : V → Bool) (s : Finset V) :=
  (s.filter fun v => col v = true) ×ˢ (s.filter fun v => col v ≠ true)

omit [DecidableEq V] in
theorem cross_two (col : V → Bool) (s : Finset V) (hs : s.card = 3)
    (mix : (∃ v ∈ s, col v = true) ∧ (∃ v ∈ s, col v = false)) :
    (crossPairs col s).card = 2 := by
  let a := (s.filter fun v => col v = true).card
  let b := (s.filter fun v => col v ≠ true).card
  obtain ⟨⟨i,hi,ci⟩,⟨j,hj,cj⟩⟩ := mix
  have ha : 0 < a := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ci⟩⟩
  have hb : 0 < b := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,by simp [cj]⟩⟩
  have hab : a + b = 3 := (filter_card_add_filter_neg_card_eq_card (fun v => col v = true)).trans hs
  rw [crossPairs,card_product]
  change a*b = 2
  rcases (show a=1 ∧ b=2 ∨ a=2 ∧ b=1 by omega) with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k]

omit [DecidableEq V] in
theorem cross_le (col : V → Bool) (s : Finset V) (hs : s.card = 7) :
    (crossPairs col s).card ≤ 12 := by
  let a := (s.filter fun v => col v = true).card
  let b := (s.filter fun v => col v ≠ true).card
  have hab : a+b = 7 := (filter_card_add_filter_neg_card_eq_card (fun v => col v = true)).trans hs
  rw [crossPairs,card_product]
  change a*b ≤ 12
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 by omega) with
    h|h|h|h|h|h|h|h <;> rw [h] <;> omega

omit [DecidableEq V] in
theorem cross_sub (col : V → Bool) {s u : Finset V} (h : s ⊆ u) :
    crossPairs col s ⊆ crossPairs col u := by
  intro p hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hx,cx⟩ := mem_filter.mp hx
  obtain ⟨hy,cy⟩ := mem_filter.mp hy
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h hx,cx⟩,mem_filter.mpr ⟨h hy,cy⟩⟩

theorem Seven.disj (h : Seven G C) (col : V → Bool) :
    (C : Set E).PairwiseDisjoint (fun e => crossPairs col (G.pts e)) := by
  intro e he f hf hne
  refine disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  obtain ⟨h₃,h₄⟩ := mem_product.mp hq
  obtain ⟨hx,hx'⟩ := mem_filter.mp h₁
  obtain ⟨hy,hy'⟩ := mem_filter.mp h₂
  have hpi : p.1 ∈ G.pts e ∩ G.pts f := mem_inter.mpr ⟨hx,(mem_filter.mp h₃).1⟩
  have hpj : p.2 ∈ G.pts e ∩ G.pts f := mem_inter.mpr ⟨hy,(mem_filter.mp h₄).1⟩
  obtain ⟨v,hv⟩ := card_eq_one.mp ((h.full he).2.2 f hf (Ne.symm hne))
  rw [hv,mem_singleton] at hpi hpj
  exact hy' (hpj.trans hpi.symm ▸ hx')

theorem Seven.no_mixed (h : Seven G C) (hm : Mixed G C) : False := by
  obtain ⟨col,hcol⟩ := hm
  let pairs : E → Finset (V × V) := fun e => crossPairs col (G.pts e)
  have sub : C.biUnion pairs ⊆ crossPairs col (verts G C) := by
    intro p hp
    obtain ⟨e,he,hp'⟩ := mem_biUnion.mp hp
    have hs : G.pts e ⊆ verts G C := fun _ hv => mem_biUnion.mpr ⟨e,he,hv⟩
    exact cross_sub col hs hp'
  have ub := (card_le_card sub).trans (cross_le col _ h.vertices)
  have lb : (C.biUnion pairs).card = 14 := by
    rw [card_biUnion (h.disj col)]
    calc
      _ = ∑ _ ∈ C, (2 : ℕ) := by
        exact sum_congr rfl fun e he => cross_two col _ (h.full he).1 (hcol e he)
      _ = _ := by simp [h.size]
  omega

theorem sixGeneral (G : Model E V) (s : Finset E)
    (mix : Mixed G s) (deg : ∀ v, (star G s v).card ≤ 3) :
    ∃ c : E → Fin 6, ∀ i, Matching G (s.filter fun e => c e = i) := by
  have noc : ∀ C ⊆ s, C.card = 7 →
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Clash G i j) → False := by
    intro C hsub hc hn
    have dg : ∀ v, (star G C v).card ≤ 3 :=
      fun v => (card_le_card (star_mon G hsub v)).trans (deg v)
    obtain ⟨col,hcol⟩ := mix
    exact Seven.no_mixed ⟨hc,dg,hn⟩ ⟨col,fun e he => hcol e (hsub he)⟩
  obtain ⟨c,hc⟩ := Six.six (clash_sym G) (clash_no G) (fun _ he => clash_degree deg he) noc
  refine ⟨c,?_⟩
  intro i e he f hf hne
  obtain ⟨he',hei⟩ := mem_filter.mp he
  obtain ⟨hf',hfi⟩ := mem_filter.mp hf
  refine disjoint_left.mpr ?_
  intro v hv hv'
  exact hc e he' f hf' ⟨hne,⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩⟩ (hei.trans hfi.symm)

theorem sixColor (G : Model E V) (s : Finset E) (mix : Mixed G s)
    (deg : ∀ v ∈ verts G s, (star G s v).card = 3) :
    ∃ c : E → Fin 6, ∀ i, Matching G (s.filter fun e => c e = i) := by
  apply sixGeneral G s mix
  intro v
  by_cases h : v ∈ verts G s
  · exact (deg v h).le
  · have hn : star G s v = ∅ := by
      exact eq_empty_of_forall_not_mem fun e he =>
        h (mem_biUnion.mpr ⟨e,(mem_star.mp he).1,(mem_star.mp he).2⟩)
    simp [hn]

end Peel
