import FixBlocks
import FixIndependent
import FixRound

/-! A common alphabet of subsets supports all finite component laws. Every
assignment, including a zero-probability one, is decoded to a matching. -/
open Finset
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E]
  {G : Peel.Model E V} {s t a : Finset E} {d : ℕ} {key : E → E}
  {time : E → ℕ}

abbrev Input (E : Type) := E → Finset E
abbrev Prob (E : Type) := E → Finset E → ℚ
abbrev Selection (E : Type) := Input E → Finset E

structure Sim (G : Peel.Model E V) (s : Finset E) (time : E → ℕ) (key : E → E)
    (t : Finset E) (p : Prob E) (pick : Selection E) : Prop where
  good : Good p
  sub : ∀ x, pick x ⊆ t
  valid : ∀ x, Peel.Matching G (pick x)
  half : ∀ e ∈ t, avg p (chosen pick e) = G.z e / 2
  reads : ∀ e ∈ t, ∀ x y,
    (∀ i, Peel.Depends G s time key e i → x i = y i) → (e ∈ pick x ↔ e ∈ pick y)

def weight (L : Peel.Law E) (S : Finset E) : ℚ :=
  ∑ i ∈ L.support, if L.pick i = S then L.wt i else 0

noncomputable def decode (L : Peel.Law E) (S : Finset E) : Finset E := by
  classical
  exact if ∃ i ∈ L.support, L.pick i = S then S else ∅

variable {L : Peel.Law E}

omit [DecidableEq V] in
theorem push (L : Peel.Law E) (g : Finset E → ℚ) :
    ∑ S, weight L S * g S = ∑ i ∈ L.support, L.wt i * g (L.pick i) := by
  simp only [weight,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]

omit [Fintype E] [DecidableEq V] in
theorem decode_ok (h : Peel.Assigned G a L) (S : Finset E) :
    Peel.Matching G (decode L S) := by
  classical
  unfold decode
  split
  · rename_i hh
    obtain ⟨i,hi,rfl⟩ := hh
    exact h.match_ok i hi
  simp [Peel.Matching]

omit [Fintype E] [DecidableEq V] in
theorem decode_pick (L : Peel.Law E) (i : L.Ω) (hi : i ∈ L.support) :
    decode L (L.pick i) = L.pick i := by
  classical
  exact if_pos ⟨i,hi,rfl⟩

omit [DecidableEq V] in
theorem seed_good {u : E → Finset E} {K : E → Peel.Law E}
    (hK : ∀ i, Peel.Assigned G (u i) (K i)) : Good (fun i => weight (K i)) := by
  constructor
  · intro i S
    refine sum_nonneg fun j hj => ?_
    split
    · exact (hK i).pos _ hj
    exact le_rfl
  intro i
  simpa [(hK i).total] using push (K i) (fun _ => 1)

/-- One independent alphabet symbol per core block. -/
theorem seed (ha : a ⊆ s) (hk : Partition G a d key)
    (hl : ∀ u ⊆ a, u.card ≤ d → Peel.HasHalf G u) (time : E → ℕ) :
    ∃ p pick, Sim G s time key a p pick := by
  let u (i : E) := a.filter fun e => key e = i
  have hL (i : E) : ∃ L, Peel.Assigned G (u i) L :=
    hl _ (filter_subset _ _) (hk.small i)
  choose K hK using hL
  let p := fun i => weight (K i)
  let pick (x : Input E) := a.filter fun e => e ∈ decode (K (key e)) (x (key e))
  have hp : Good p := seed_good hK
  refine ⟨p,pick,hp,fun x => filter_subset _ _,?_,?_,?_⟩
  · intro x e he f hf hne
    obtain ⟨he,he'⟩ := mem_filter.mp he
    obtain ⟨hf,hf'⟩ := mem_filter.mp hf
    by_contra hn
    obtain ⟨v,hve,hvf⟩ := not_disjoint_iff.mp hn
    have hkey := hk.same e he f (Peel.mem_hood.mpr ⟨hf,v,hve,hvf⟩)
    rw [hkey] at hf'
    exact hn (decode_ok (hK (key e)) (x (key e)) e he' f hf' hne)
  · intro e he
    let i := key e
    let g (S : Finset E) : ℚ := if e ∈ decode (K i) S then 1 else 0
    have hc : chosen pick e = fun x => g (x i) := by
      funext x
      simp [chosen,pick,g,i,he]
    rw [hc,coord hp]
    change (∑ S, weight (K i) S * g S) = _
    rw [push,← (hK i).half e (mem_filter.mpr ⟨he,rfl⟩)]
    refine sum_congr rfl fun j hj => ?_
    simp [g,decode_pick (K i) j hj]
  intro e he x y hag
  have hxy := hag (key e) ⟨e,.own (ha he),rfl⟩
  simp [pick,hxy]

end Fixing
