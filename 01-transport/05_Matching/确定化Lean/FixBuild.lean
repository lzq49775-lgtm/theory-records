import FixToss

/-! Simulate a proper bounded schedule as one fixed product law. -/
open Finset
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E]
  {G : Peel.Model E V} {s t a : Finset E} {d m : ℕ} {key : E → E}
  {time : E → ℕ} {p : Prob E} {pick : Selection E} {e f : E}

/-- The dependency relation covers every earlier output consulted by the test. -/
theorem Sim.vacancy (h : Sim G s time key t p pick) (ht : t ⊆ s)
    (hs : Peel.Schedule G s a m time) (he : e ∈ s \ a) (het : e ∉ t)
    (htime : ∀ f ∈ t, time f ≤ time e)
    (x y : Input E) (hag : ∀ i, Peel.Depends G s time key e i → x i = y i) :
    Disjoint (pick x) (Peel.hood G (insert e t) e) ↔
      Disjoint (pick y) (Peel.hood G (insert e t) e) := by
  have he' := (mem_sdiff.mp he).1
  have hstep (f : E) (hf : f ∈ t) (hn : f ∈ Peel.hood G (insert e t) e) :
      f ∈ pick x ↔ f ∈ pick y := by
    have hfe : f ≠ e := fun hh => het (hh ▸ hf)
    have hns := Peel.hood_mon G (insert_subset he' ht) e hn
    have hlt := lt_of_le_of_ne (htime f hf) (hs.distinct e he f hns hfe)
    apply h.reads f hf x y
    rintro i ⟨g,hg,hkey⟩
    exact hag i ⟨g,.via he' hns hlt hg,hkey⟩
  constructor
  · intro hh
    refine disjoint_left.mpr fun f hf hn => ?_
    exact disjoint_left.mp hh ((hstep f (h.sub y hf) hn).mpr hf) hn
  intro hh
  refine disjoint_left.mpr fun f hf hn => ?_
  exact disjoint_left.mp hh ((hstep f (h.sub x hf) hn).mp hf) hn

theorem Sim.insertOne (h : Sim G s time key t p pick) (ht : t ⊆ s)
    (hs : Peel.Schedule G s a m time) (hk : Partition G a d key) (he : e ∈ s \ a)
    (het : e ∉ t) (htime : ∀ f ∈ t, time f ≤ time e) :
    ∃ q out, Sim G s time key (insert e t) q out := by
  let S := insert e t
  let N := Peel.hood G S e
  obtain ⟨hes,hea⟩ := mem_sdiff.mp he
  have hload : ∑ f ∈ N, G.z f ≤ 2 := by
    refine (Peel.sum_mon (G := G) ?_).trans (hs.load e he)
    intro f hf
    have hfn := Peel.hood_mon G (insert_subset hes ht) e hf
    refine mem_filter.mpr ⟨hfn,?_⟩
    rcases mem_insert.mp (Peel.mem_hood.mp hf).1 with hfe | hft
    · exact le_of_eq (congrArg time hfe)
    exact htime f hft
  have hav := h.assigned.available (s := S) (mem_insert_self e t) het hload
  obtain ⟨c,hc,hc',hcoin⟩ := Peel.coin (div_nonneg (G.pos e) (by norm_num)) hav
  let q := coin p e {e} ∅ c
  have hu := h.unused hk hea het htime
  have hn (x : Input E) : e ∉ pick x := fun hh => het (h.sub x hh)
  refine ⟨q,addEdge e N pick,good_coin h.good _ _ _ hc hc',?_,?_,?_,?_⟩
  · intro x
    unfold addEdge
    split
    · exact insert_subset (mem_insert_self _ _) (Subset.trans (h.sub x) (subset_insert _ _))
    exact Subset.trans (h.sub x) (subset_insert _ _)
  · intro x
    unfold addEdge
    split
    · rename_i htest
      exact (h.valid x).extend (Subset.trans (h.sub x) (subset_insert _ _)) htest.1
    exact h.valid x
  · intro f hf
    by_cases hfe : f = e
    · subst f
      have hx := toss_avg h.good N hn hu hc hc'
      exact hx.trans ((mul_comm _ _).trans hcoin)
    exact (old_avg h.good N hfe hu hc hc').trans
      (h.half _ ((mem_insert.mp hf).resolve_left hfe))
  intro f hf x y hag
  by_cases hfe : f = e
  · subst f
    have hsx := hag e ⟨e,.own hes,hk.outside e hea⟩
    rw [fresh hn,fresh hn]
    exact and_congr (h.vacancy ht hs he het htime x y hag) (by rw [hsx])
  rw [old hfe,old hfe]
  exact h.reads f ((mem_insert.mp hf).resolve_left hfe) x y hag

/-- Remove a latest edge, build all previous ones, then insert it with its own coin. -/
theorem build_aux (ha : a ⊆ s) (hs : Peel.Schedule G s a m time) (hk : Partition G a d key)
    (hl : ∀ u ⊆ a, u.card ≤ d → Peel.HasHalf G u)
    (ht : t ⊆ s \ a) : ∃ p pick, Sim G s time key (t ∪ a) p pick := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases hn : t.Nonempty
    · obtain ⟨e,he,hmax⟩ := exists_max_image t time hn
      obtain ⟨p,pick,h⟩ := ih _ (erase_ssubset he) (Subset.trans (erase_subset _ _) ht)
      have hu : t.erase e ∪ a ⊆ s := union_subset
        (Subset.trans (erase_subset _ _) (Subset.trans ht sdiff_subset)) ha
      have hne : e ∉ t.erase e ∪ a := by simp [(mem_sdiff.mp (ht he)).2]
      have htime (f : E) (hf : f ∈ t.erase e ∪ a) : time f ≤ time e := by
        rcases mem_union.mp hf with hft | hfa
        · exact hmax f (mem_erase.mp hft).2
        rw [(hs.zero f (ha hfa)).mpr hfa]
        exact Nat.zero_le _
      have hh := h.insertOne hu hs hk (ht he) hne htime
      rw [← insert_union,insert_erase he] at hh
      exact hh
    simpa [not_nonempty_iff_eq_empty.mp hn] using seed ha hk hl time

theorem build (ha : a ⊆ s) (hs : Peel.Schedule G s a m time) (hk : Partition G a d key)
    (hl : ∀ u ⊆ a, u.card ≤ d → Peel.HasHalf G u) :
    ∃ p pick, Sim G s time key s p pick := by
  simpa only [sdiff_union_of_subset ha] using
    build_aux ha hs hk hl (t := s \ a) Subset.rfl

end Fixing
