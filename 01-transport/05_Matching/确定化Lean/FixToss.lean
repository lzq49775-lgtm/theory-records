import FixSeed

/-! Replace a still-unused coordinate by a rational coin. -/
open Finset
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E]
  {G : Peel.Model E V} {s t a : Finset E} {d : ℕ} {key : E → E}
  {time : E → ℕ} {p : Prob E} {pick : Selection E} {e f : E}

def directLaw (p : Prob E) (pick : Selection E) : Peel.Law E where
  Ω := Input E
  support := univ
  wt := density p
  pick := pick

theorem Sim.assigned (h : Sim G s time key t p pick) :
    Peel.Assigned G t (directLaw p pick) := by
  refine ⟨fun x _ => h.good.nonneg x,h.good.total,fun x _ => h.sub x,fun x _ => h.valid x,?_⟩
  intro e he
  rw [← h.half e he]
  refine sum_congr rfl fun x _ => ?_
  simp [directLaw,chosen]

omit [Fintype E] in
theorem descends (h : Peel.Uses G s time e f) : e = f ∨ time f < time e := by
  induction h with
  | own => exact Or.inl rfl
  | via _ _ ht _ ih =>
    rcases ih with he | hh
    · exact Or.inr (he ▸ ht)
    exact Or.inr (hh.trans ht)

theorem Sim.unused (h : Sim G s time key t p pick) (hk : Partition G a d key)
    (hea : e ∉ a) (het : e ∉ t) (ht : ∀ f ∈ t, time f ≤ time e)
    (x y : Input E) (hxy : ∀ i ∈ univ.erase e, x i = y i) :
    pick x = pick y := by
  ext f
  by_cases hf : f ∈ t
  · apply h.reads f hf x y
    rintro i ⟨g,hg,hgi⟩
    refine hxy _ (mem_erase.mpr ⟨?_,mem_univ _⟩)
    intro hi
    have hge := hk.unique hea (hgi.trans hi)
    rcases descends hg with hfg | hlt
    · exact het ((hfg.trans hge) ▸ hf)
    rw [hge] at hlt
    exact not_lt_of_ge (ht f hf) hlt
  exact iff_of_false (fun hh => hf (h.sub x hh)) (fun hh => hf (h.sub y hh))

def vacant (N : Finset E) (pick : Selection E) (x : Input E) : ℚ :=
  if Disjoint (pick x) N then 1 else 0

def addEdge (e : E) (N : Finset E) (pick : Selection E) (x : Input E) : Finset E :=
  if Disjoint (pick x) N ∧ e ∈ x e then insert e (pick x) else pick x

omit [Fintype E] in
theorem old {N : Finset E} (h : f ≠ e) (x : Input E) :
    f ∈ addEdge e N pick x ↔ f ∈ pick x := by
  unfold addEdge
  split <;> simp [h]

omit [Fintype E] in
theorem fresh {N : Finset E} (hne : ∀ x, e ∉ pick x) (x : Input E) :
    e ∈ addEdge e N pick x ↔ Disjoint (pick x) N ∧ e ∈ x e := by
  unfold addEdge
  split <;> simp_all

omit [Fintype E] in
theorem tossed_form (N : Finset E) (hne : ∀ x, e ∉ pick x) :
    chosen (addEdge e N pick) e =
      fun x => vacant N pick x * (if e ∈ x e then 1 else 0) := by
  funext x
  simp only [chosen,fresh hne,vacant]
  split_ifs <;> simp_all

theorem toss_avg (hp : Good p) (N : Finset E) (hne : ∀ x, e ∉ pick x)
    (hu : ∀ x y : Input E, (∀ i ∈ univ.erase e, x i = y i) → pick x = pick y)
    {c : ℚ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    avg (coin p e {e} ∅ c) (chosen (addEdge e N pick) e) =
      (directLaw p pick).free N * c := by
  let q := coin p e {e} ∅ c
  have hq : Good q := good_coin hp _ _ _ hc hc'
  have hv : Reads (vacant N pick) (univ.erase e) := by
    intro x y hxy
    simp [vacant,hu x y hxy]
  have heq : ∀ i ∈ univ.erase e, q i = p i := by
    intro i hi
    funext x
    simp [q,coin,(mem_erase.mp hi).1]
  have hav : avg p (vacant N pick) = (directLaw p pick).free N := by
    refine sum_congr rfl fun x _ => ?_
    simp [vacant,directLaw]
  let g (A : Finset E) : ℚ := if e ∈ A then 1 else 0
  rw [tossed_form N hne,indep hq e hv g,agree hq hp hv heq,hav]
  have ha : ∑ x, q e x * g x = c := by
    unfold q
    rw [coin_avg]
    simp [g]
  rw [ha]

theorem old_avg (hp : Good p) (N : Finset E) (hfe : f ≠ e)
    (hu : ∀ x y : Input E, (∀ i ∈ univ.erase e, x i = y i) → pick x = pick y)
    {c : ℚ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    avg (coin p e {e} ∅ c) (chosen (addEdge e N pick) f) = avg p (chosen pick f) := by
  have he : chosen (addEdge e N pick) f = chosen pick f := by
    funext x
    simp only [chosen,old hfe]
  rw [he]
  refine agree (good_coin hp _ _ _ hc hc') hp (R := univ.erase e) ?_ ?_
  · intro x y hxy
    simp [chosen,hu x y hxy]
  intro i hi
  funext x
  simp [coin,(mem_erase.mp hi).1]

end Fixing
