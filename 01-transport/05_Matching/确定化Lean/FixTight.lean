import FixHalf
import FixCombined

/-! Retain the degree-three certificate from the proof of Peel.layered.
The initial block adapts the proof in ../消边Lean/PeelBound.lean. -/
open Finset Peel
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {G : Model E V} {s : Finset E} {n r d : ℕ}

def Layered3 (G : Model E V) (s : Finset E) (n r d : ℕ) : Prop :=
  ∃ a ⊆ s, ∃ core, ∃ k ≤ 7*d,
    OrderOK G k a core ∧ SmallCore G core d ∧ Degree G core 3 ∧
    (∀ v, (star G a v).card ≤ d) ∧
    (d : ℚ) * ∑ e ∈ s \ a, G.z e ≤ 12*n + 5*d*r

/-- The whole bounded-batch decomposition, assuming the sparse support estimates. -/
theorem layered3 (hs : Feas G s) (hsp : Sparse G s n r) (hd : 2 ≤ d) :
    Layered3 G s n r d := by
  have htr := trim_sub G s d
  have hN := (card_le_card htr).trans hsp.1
  obtain ⟨k,hk,t,ho,hl⟩ := stop (hs.sub htr) (show 0 < d by omega) hN
  have hts := Subset.trans ho.sub htr
  have hcs := Subset.trans (clean_sub G t) hts
  obtain ⟨c,hc,hnum,hcore⟩ := residual_core (clean_degree G t) d
  have hcnt := hnum.trans ((card_le_card hcs).trans hsp.1)
  have hcost := costs hs hd (Subset.trans hc hcs) hsp.1 (hsp.2 t hts) hts hl hcnt
  let b := spoil G t ∪ c
  have hb : t \ b = clean G t \ c := by
    ext e
    simp [b, clean, and_assoc]
  have hfront := ho.discard b
  rw [hb] at hfront
  have htail := run_ok (hs.sub (Subset.trans (show clean G t \ c ⊆ clean G t from sdiff_subset)
    hcs)) (4*d)
  refine ⟨trim G s d \ b,Subset.trans sdiff_subset htr,_,k+4*d,by omega,
    hfront.append htail,hcore,?_,?_,hcost⟩
  · have hdeg : Degree G (clean G t) 3 := clean_degree G t
    exact hdeg.sub (Subset.trans htail.sub sdiff_subset)
  intro v
  exact (card_le_card (star_mon G sdiff_subset v)).trans (trim_degree G hs d v)


variable [Fintype E]

theorem simulate3 {a core : Finset E} {k : ℕ}
    (hdeg : Degree G a d) (ho : OrderOK G k a core) (hc : SmallCore G core d)
    (hk : k ≤ 7*d) (hd : 2 ≤ d) (h3 : Degree G core 3)
    (hfa : Feas G a) (hcol : Colorable G a d) :
    ∃ key time p pick, Sim G a time key a p pick ∧
      Bounded G a time key d (21*d^2) := by
  obtain ⟨key,hkey⟩ := partition hc
  obtain ⟨time,hs,hb⟩ := times_and_bounds ho hdeg hd hk key (hkey.fibers (by omega) a)
  have hl (u : Finset E) (hu : u ⊆ core) (huc : u.card ≤ d) : HasHalf G u := by
    have hua := Subset.trans hu ho.sub
    exact core_half (h3.sub hu) (hfa.sub hua) huc (hcol.sub hua rfl)
  obtain ⟨p,pick,h⟩ := build ho.sub hs hkey hl
  exact ⟨key,time,p,pick,h,hb⟩

end Fixing
