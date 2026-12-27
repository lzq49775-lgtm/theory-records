import PeelMain

/-! Time labels for conflict-free reverse insertion. Time zero denotes the core. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable {G : Model E V} {s t : Finset E} {k d : ℕ}

def Degree (G : Model E V) (s : Finset E) (d : ℕ) : Prop :=
  ∀ v, (star G s v).card ≤ d

omit [DecidableEq E] in
theorem Degree.sub (h : Degree G s d) (ht : t ⊆ s) : Degree G t d :=
  fun v => (card_le_card (star_mon G ht v)).trans (h v)

theorem Degree.hood_count (h : Degree G s d) (e : E) : (hood G s e).card ≤ 3*d :=
  (card_biUnion_le_card_mul _ (star G s) d (fun v _ => h v)).trans (Nat.mul_le_mul_right d (G.rank e))

/-- Greedy coloring needs strictly fewer than 3d other colors at each insertion. -/
theorem Degree.color (h : Degree G s d) (hd : 0 < d) :
    ∃ c : E → Fin (3*d), ∀ e ∈ s, ∀ f ∈ hood G s e, f ≠ e → c f ≠ c e := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0,by omega⟩,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨c,hc⟩ := ih (h.sub (subset_insert x s))
    let u := (hood G (insert x s) x).erase x
    have hsmall : (u.image c).card < 3*d := by
      have hlt : u.card < (hood G (insert x s) x).card :=
        card_lt_card (erase_ssubset (mem_self G (mem_insert_self _ _)))
      exact lt_of_le_of_lt card_image_le (hlt.trans_le (h.hood_count x))
    have hnew : ∃ i : Fin (3*d), i ∉ u.image c := by
      by_contra! hn
      have ha := card_le_card (show univ ⊆ u.image c from fun i _ => hn i)
      rw [card_univ,Fintype.card_fin] at ha
      omega
    obtain ⟨i,hi⟩ := hnew
    refine ⟨fun e => if e = x then i else c e,?_⟩
    intro e he f hf hne
    obtain ⟨hfins,hmeet⟩ := mem_hood.mp hf
    by_cases hex : e = x
    · subst e
      have hf' : f ∈ u := mem_erase.mpr ⟨hne,mem_hood.mpr ⟨hfins,hmeet⟩⟩
      simp only [if_neg hne,if_pos rfl]
      exact fun heq => hi (mem_image.mpr ⟨f,hf',heq⟩)
    by_cases hfx : f = x
    · subst f
      obtain ⟨v,hve,hvx⟩ := hmeet
      have he' : e ∈ u := mem_erase.mpr ⟨hex,mem_hood.mpr ⟨he,v,hvx,hve⟩⟩
      simp only [if_neg hex,if_pos rfl]
      exact fun heq => hi (mem_image.mpr ⟨e,he',heq.symm⟩)
    simp only [if_neg hfx,if_neg hex]
    exact hc e ((mem_insert.mp he).resolve_left hex) f
      (mem_hood.mpr ⟨(mem_insert.mp hfins).resolve_left hfx,hmeet⟩) hne

structure Schedule (G : Model E V) (s core : Finset E) (m : ℕ) (time : E → ℕ) : Prop where
  bounded : ∀ e ∈ s, time e ≤ m
  zero : ∀ e ∈ s, time e = 0 ↔ e ∈ core
  distinct : ∀ e ∈ s \ core, ∀ f ∈ hood G s e, f ≠ e → time f ≠ time e
  load : ∀ e ∈ s \ core, ∑ f ∈ (hood G s e).filter (fun f => time f ≤ time e), G.z f ≤ 2

theorem OrderOK.schedule (ho : OrderOK G k s t) (h : Degree G s d) (hd : 0 < d) :
    ∃ time, Schedule G s t (3*d*k) time := by
  induction ho with
  | zero s =>
    refine ⟨fun _ => 0,fun _ _ => Nat.zero_le _,fun _ he => iff_of_true rfl he,?_,?_⟩ <;> simp
  | @cons a b u k hb hm htail ih =>
    obtain ⟨t,ht⟩ := ih (h.sub hb)
    obtain ⟨c,hc⟩ := h.color hd
    let T (e : E) := if e ∈ b then t e else 3*d*k + (c e).val + 1
    have hfront (e : E) (he : e ∉ b) : 3*d*k < T e := by
      simp only [T,if_neg he]
      omega
    have hback (e : E) (he : e ∈ b) : T e ≤ 3*d*k := by
      simpa only [T,if_pos he] using ht.bounded e he
    refine ⟨T,?_,?_,?_,?_⟩
    · intro e _
      rw [Nat.mul_succ]
      by_cases he : e ∈ b
      · exact le_trans (hback e he) (Nat.le_add_right _ _)
      simp only [T,if_neg he]
      have := (c e).isLt
      omega
    · intro e _
      by_cases he : e ∈ b
      · simpa only [T,if_pos he] using ht.zero e he
      have heu : e ∉ u := fun hh => he (htail.sub hh)
      simp [T,he,heu]
    · intro e he f hf hne
      obtain ⟨he,hnu⟩ := mem_sdiff.mp he
      by_cases heb : e ∈ b
      · by_cases hfb : f ∈ b
        · have hf' : f ∈ hood G b e := mem_hood.mpr ⟨hfb,(mem_hood.mp hf).2⟩
          simpa only [T,if_pos heb,if_pos hfb] using ht.distinct e (mem_sdiff.mpr ⟨heb,hnu⟩) f hf' hne
        exact ne_of_gt ((hback e heb).trans_lt (hfront f hfb))
      by_cases hfb : f ∈ b
      · exact ne_of_lt ((hback f hfb).trans_lt (hfront e heb))
      simp only [T,if_neg heb,if_neg hfb]
      have hne' : (c f).val ≠ (c e).val := fun h => hc e he f hf hne (Fin.ext h)
      omega
    · intro e he
      obtain ⟨he,hnu⟩ := mem_sdiff.mp he
      by_cases heb : e ∈ b
      · refine (sum_mon (G := G) (t := (hood G a e).filter fun f => T f ≤ T e) ?_).trans (ht.load e (mem_sdiff.mpr ⟨heb,hnu⟩))
        intro f hf
        obtain ⟨hf,htf⟩ := mem_filter.mp hf
        have hfb : f ∈ b := by
          exact of_not_not fun hn => (not_lt_of_ge (htf.trans (hback e heb))) (hfront f hn)
        exact mem_filter.mpr ⟨mem_hood.mpr ⟨hfb,(mem_hood.mp hf).2⟩,
          by simpa only [T,if_pos heb,if_pos hfb] using htf⟩
      exact (sum_mon (filter_subset _ _)).trans (hm e (mem_sdiff.mpr ⟨he,heb⟩))

end Peel
