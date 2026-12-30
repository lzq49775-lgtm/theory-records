import FixBuild

/-! Convert the certified path counts to read and influence bounds. -/
open Finset
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E]
  {G : Peel.Model E V} {s a : Finset E} {d k r : ℕ} {key : E → E}
  {time : E → ℕ} {p : Prob E} {pick : Selection E}

def radius (d : ℕ) := (3*d)^(21*d^2)
def charge (r d : ℕ) := r * radius d * (d * radius d)^2

theorem Sim.read_bounds (h : Sim G s time key s p pick)
    (hb : Peel.Bounded G s time key d (21*d^2)) :
    ∃ read : E → Finset E,
      (∀ e ∈ s, Reads (chosen pick e) (read e)) ∧
      (∀ e ∈ s, (read e).card ≤ radius d) ∧
      (∀ i, (affected s read i).card ≤ d*radius d) := by
  classical
  let read (e : E) := univ.filter fun i => Peel.Depends G s time key e i
  refine ⟨read,?_,?_,?_⟩
  · intro e he x y hag
    have hi := h.reads e he x y (fun i hi => hag i (mem_filter.mpr ⟨mem_univ _,hi⟩))
    simp [chosen,hi]
  · intro e he
    obtain ⟨u,hu,hsub⟩ := hb.1 e he
    exact (card_le_card (show read e ⊆ u from fun i hi => hsub i (mem_filter.mp hi).2)).trans hu
  intro i
  obtain ⟨u,hu,hsub⟩ := hb.2 i
  refine (card_le_card ?_).trans hu
  intro e he
  exact hsub e (mem_filter.mp (mem_filter.mp he).2).2

/-- Derandomize an actual local simulation of the reverse schedule. -/
theorem Sim.round (h : Sim G s time key s p pick)
    (hb : Peel.Bounded G s time key d (21*d^2)) (hd : 2 ≤ d)
    (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ M j ∧ ∀ e ∈ s, 0 ≤ w j e ∧ w j e ≤ M j) :
    ∃ S ⊆ s, Peel.Matching G S ∧
      ∀ j, let loss := (∑ e ∈ s, G.z e * w j e)/2 - ∑ e ∈ S, w j e
           0 ≤ loss ∧ loss ≤ (charge r d : ℚ)*M j := by
  obtain ⟨read,hread,hR,hT⟩ := h.read_bounds hb
  have hd' : 0 < d := by omega
  have hp : 0 < d * radius d * radius d := by unfold radius; positivity
  obtain ⟨S,hS,hok,hl⟩ := round_match h.good w M hw hread hR hT hp h.valid
  refine ⟨S,hS,hok,?_⟩
  intro j
  have he : ∑ e ∈ s, avg p (chosen pick e) * w j e = (∑ e ∈ s, G.z e * w j e)/2 := by
    rw [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [h.half e he]
    ring
  have hlj := hl j
  dsimp only at hlj
  rw [he] at hlj
  exact hlj

/-- A bounded decomposition plus the small matching laws suffice.
No product simulator, input coloring or prespecified local reads are assumed. -/
theorem round_schedule (hdeg : Peel.Degree G s d) (ho : Peel.OrderOK G k s a)
    (hc : Peel.SmallCore G a d) (hk : k ≤ 7*d) (hd : 2 ≤ d)
    (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ M j ∧ ∀ e ∈ s, 0 ≤ w j e ∧ w j e ≤ M j)
    (hl : ∀ u ⊆ a, u.card ≤ d → Peel.HasHalf G u) :
    ∃ S ⊆ s, Peel.Matching G S ∧
      ∀ j, let loss := (∑ e ∈ s, G.z e * w j e)/2 - ∑ e ∈ S, w j e
           0 ≤ loss ∧ loss ≤ (charge r d : ℚ)*M j := by
  obtain ⟨key,hkey⟩ := partition hc
  obtain ⟨time,hs,hb⟩ := Peel.times_and_bounds ho hdeg hd hk key (hkey.fibers (by omega) s)
  obtain ⟨p,pick,h⟩ := build ho.sub hs hkey hl
  exact h.round hb hd w M hw

end Fixing
