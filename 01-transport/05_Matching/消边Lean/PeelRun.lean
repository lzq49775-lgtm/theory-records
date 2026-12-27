import PeelCore

/-! Certificates with a bounded number of batches. Batches may be empty. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq E] [DecidableEq V]

inductive OrderOK (G : Model E V) : ℕ → Finset E → Finset E → Prop
  | zero (s : Finset E) : OrderOK G 0 s s
  | cons {s t u : Finset E} {k : ℕ} (sub : t ⊆ s)
      (mass : ∀ e ∈ s \ t, ∑ f ∈ hood G s e, G.z f ≤ 2)
      (next : OrderOK G k t u) : OrderOK G (k+1) s u

variable {G : Model E V} {s t u : Finset E} {k l : ℕ}

theorem OrderOK.sub (h : OrderOK G k s t) : t ⊆ s := by
  induction h with
  | zero => exact Subset.rfl
  | cons hs _ _ ih => exact Subset.trans ih hs

theorem OrderOK.append (h : OrderOK G k s t) (h' : OrderOK G l t u) :
    OrderOK G (k+l) s u := by
  induction h with
  | zero => simpa using h'
  | cons hs hm _ ih =>
    rw [Nat.succ_add]
    exact .cons hs hm (ih h')

theorem OrderOK.discard (h : OrderOK G k s t) (b : Finset E) :
    OrderOK G k (s \ b) (t \ b) := by
  induction h with
  | zero => exact .zero _
  | @cons s t u k hs hm _ ih =>
    refine .cons (fun _ he => ?_) (fun e he => ?_) ih
    · exact mem_sdiff.mpr ⟨hs (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
    · obtain ⟨he,hnt⟩ := mem_sdiff.mp he
      obtain ⟨he,hnb⟩ := mem_sdiff.mp he
      have hne : e ∉ t := fun h => hnt (mem_sdiff.mpr ⟨h,hnb⟩)
      exact (sum_mon (hood_mon G sdiff_subset e)).trans (hm e (mem_sdiff.mpr ⟨he,hne⟩))

theorem one_round (hs : Feas G s) (h : OrderOK G k (step G s) t) :
    OrderOK G (k+1) s t := by
  refine .cons (step_sub G s) (fun e he => ?_) h
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  exact closed_mass hs he (by by_contra h; exact hn (mem_step.mpr ⟨he,h⟩))

/-- The decreasing potential is 3d times the number of live edges. -/
theorem stop_aux {d N fuel : ℕ} (hs : Feas G s) (hd : 0 < d)
    (hf : 3*d*s.card ≤ fuel*N) :
    ∃ k ≤ fuel, ∃ t, OrderOK G k s t ∧ d * (Low G t).card ≤ N := by
  induction fuel generalizing s with
  | zero =>
    have hem : s = ∅ := by
      by_contra h
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      have hpos : 0 < 3*d*s.card := by positivity
      omega
    exact ⟨0,le_rfl,s,.zero _,by simp [hem,Low,verts]⟩
  | succ fuel ih =>
    by_cases h : d * (Low G s).card ≤ N
    · exact ⟨0, Nat.zero_le _,s,.zero _,h⟩
    have hcut := Nat.mul_le_mul_left d (batch_size G s)
    have hpart := card_sdiff_add_card_eq_card (step_sub G s)
    have hnew : 3*d*(step G s).card ≤ fuel*N := by
      rw [Nat.succ_mul] at hf
      nlinarith [congrArg (fun a => 3*d*a) hpart]
    obtain ⟨k,hk,t,ht,hcost⟩ := ih (hs.sub (step_sub G s)) hnew
    exact ⟨k+1,Nat.succ_le_succ hk,t,one_round hs ht,hcost⟩

theorem stop {d N : ℕ} (hs : Feas G s) (hd : 0 < d) (hN : s.card ≤ N) :
    ∃ k ≤ 3*d, ∃ t, OrderOK G k s t ∧ d * (Low G t).card ≤ N :=
  stop_aux hs hd (Nat.mul_le_mul_left _ hN)

noncomputable def run (G : Model E V) (s : Finset E) : ℕ → Finset E
  | 0 => s
  | k+1 => step G (run G s k)

omit [DecidableEq E] in
theorem run_sub (G : Model E V) (s : Finset E) (k : ℕ) : run G s k ⊆ s := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact Subset.trans (step_sub G _) ih

theorem run_ok (hs : Feas G s) (k : ℕ) : OrderOK G k s (run G s k) := by
  induction k with
  | zero => exact .zero _
  | succ k ih => exact ih.append (one_round (hs.sub (run_sub G s k)) (.zero _))

/- Positive degree at most two decreases strictly in the next round. -/
omit [DecidableEq E] in
theorem two_rounds (G : Model E V) (s : Finset E) (v : V) (hc : (star G s v).card ≤ 2) :
    star G (step G (step G s)) v = ∅ := by
  have drop (t : Finset E) (hp : (star G t v).Nonempty) (hl : (star G t v).card ≤ 2) :
      (star G (step G t) v).card < (star G t v).card := by
    obtain ⟨e,he,hn⟩ := low_loss hl hp
    exact card_lt_card ((ssubset_iff_of_subset (star_mon G (step_sub G t) v)).mpr
      ⟨e,he,fun h => hn (mem_star.mp h).1⟩)
  by_contra hn
  have hp := nonempty_iff_ne_empty.mpr hn
  have hp' := hp.mono (star_mon G (step_sub G (step G s)) v)
  have h1 := drop s (hp'.mono (star_mon G (step_sub G s) v)) hc
  have h2 := drop (step G s) hp' (by omega)
  have h3 := card_pos.mpr hp
  omega

end Peel
