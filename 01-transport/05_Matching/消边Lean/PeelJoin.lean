import PeelMain
import PeelExtend

/-! Join independent component laws, then insert the certified batches.
The small-component theorem itself is an explicit external input. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]
variable {G : Model E V} {s t u : Finset E} {L K : Law E} {d r : ℕ}

def Law.join (L K : Law E) : Law E where
  Ω := L.Ω × K.Ω
  support := L.support ×ˢ K.support
  wt a := L.wt a.1 * K.wt a.2
  pick a := L.pick a.1 ∪ K.pick a.2

omit [DecidableEq V] in
theorem join_mass_left (L : Law E) (h : Assigned G u K) {e : E} (he : e ∉ u) :
    (L.join K).mass e = L.mass e := by
  simp only [Law.mass, Law.join, sum_product]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ j ∈ K.support, (if e ∈ L.pick i then L.wt i else 0) * K.wt j := by
      refine sum_congr rfl fun j hj => ?_
      have hn : e ∉ K.pick j := fun hh => he (h.sub j hj hh)
      by_cases hh : e ∈ L.pick i <;> simp [hh,hn]
    _ = _ := by rw [← mul_sum,h.total,mul_one]

omit [DecidableEq V] in
theorem join_mass_right (h : Assigned G t L) (K : Law E) {e : E} (he : e ∉ t) :
    (L.join K).mass e = K.mass e := by
  simp only [Law.mass, Law.join, sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ j ∈ L.support, L.wt j * (if e ∈ K.pick i then K.wt i else 0) := by
      refine sum_congr rfl fun j hj => ?_
      have hn : e ∉ L.pick j := fun hh => he (h.sub j hj hh)
      by_cases hh : e ∈ K.pick i <;> simp [hh,hn]
    _ = _ := by rw [← sum_mul,h.total,one_mul]

omit [DecidableEq V] in
theorem HasHalf.join (h : HasHalf G t) (h' : HasHalf G u) (hd : Disjoint t u)
    (hsep : ∀ e ∈ t, ∀ f ∈ u, Disjoint (G.pts e) (G.pts f)) : HasHalf G (t ∪ u) := by
  obtain ⟨L,hl⟩ := h
  obtain ⟨K,hk⟩ := h'
  refine ⟨L.join K,?_,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    exact mul_nonneg (hl.pos _ hi) (hk.pos _ hj)
  · simp only [Law.join, sum_product, ← mul_sum, hk.total, mul_one, hl.total]
  · intro a ha
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    exact union_subset_union (hl.sub _ hi) (hk.sub _ hj)
  · intro a ha e he f hf hne
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    rcases mem_union.mp he with hel | hek <;> rcases mem_union.mp hf with hfl | hfk
    · exact hl.match_ok _ hi _ hel _ hfl hne
    · exact hsep e (hl.sub _ hi hel) f (hk.sub _ hj hfk)
    · exact (hsep f (hl.sub _ hi hfl) e (hk.sub _ hj hek)).symm
    · exact hk.match_ok _ hj _ hek _ hfk hne
  · intro e he
    rcases mem_union.mp he with het | heu
    · exact (join_mass_left L hk (disjoint_left.mp hd het)).trans (hl.half e het)
    exact (join_mass_right hl K (disjoint_left.mp hd.symm heu)).trans (hk.half e heu)

theorem SmallCore.sub (h : SmallCore G s d) (ht : t ⊆ s) : SmallCore G t d := by
  intro e he
  obtain ⟨a,ha,hc,hk⟩ := h e (ht he)
  exact ⟨t ∩ a,mem_inter.mpr ⟨he,ha⟩,hc.restrict ht,(card_le_card inter_subset_right).trans hk⟩

theorem SmallCore.glue (h : SmallCore G s d)
    (hl : ∀ a ⊆ s, a.card ≤ d → HasHalf G a) : HasHalf G s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨e,he⟩ := hs
      obtain ⟨a,ha,hc,hk⟩ := h e he
      have hlt : s \ a ⊂ s := (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨e,he,fun h => (mem_sdiff.mp h).2 ha⟩
      have hrest := ih _ hlt (h.sub sdiff_subset)
        (fun t ht => hl t (Subset.trans ht sdiff_subset))
      have hsep (f : E) (hf : f ∈ a) (g : E) (hg : g ∈ s \ a) : Disjoint (G.pts f) (G.pts g) := by
        apply disjoint_left.mpr
        intro v hv hvg
        exact (mem_sdiff.mp hg).2 (hc.2 f hf (mem_hood.mpr ⟨(mem_sdiff.mp hg).1,v,hv,hvg⟩))
      have hjoin := (hl a hc.1 hk).join hrest disjoint_sdiff_self_right hsep
      simpa only [union_sdiff_of_subset hc.1] using hjoin
    exact hl s Subset.rfl (by simp [not_nonempty_iff_eq_empty.mp hs])

/-- It suffices to realize exact half marginals on at most d edges. -/
theorem from_small (hs : Feas G s) (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ M j ∧ ∀ e ∈ s, 0 ≤ w j e ∧ w j e ≤ M j)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d)
    (hl : ∀ H : Model E V, H.pts = G.pts → ∀ a ⊆ s, a.card ≤ d → Feas H a → HasHalf H a) :
    ∃ H : Model E V, H.pts = G.pts ∧ ∃ a ⊆ s, Feas H a ∧ HasHalf H a ∧
      ∀ j, let loss := (∑ e ∈ s, G.z e * w j e) - ∑ e ∈ a, H.z e * w j e
           0 ≤ loss ∧ (d : ℚ) * loss ≤ (12*rows.card + 5*d*r)*M j := by
  obtain ⟨H,hH,a,ha,hfa,_,⟨core,k,_,ho,hc⟩,hm⟩ := structural hs w M hw rows hr hd
  refine ⟨H,hH,a,ha,hfa,ho.extend (hc.glue ?_),hm⟩
  intro b hb hcard
  have hba := Subset.trans hb ho.sub
  exact hl H hH b (Subset.trans hba ha) hcard (hfa.sub hba)

end Peel
