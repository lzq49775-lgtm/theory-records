import FixCombined

/-! A common nonnegative error vector, valid even for signed statistics. -/
open Finset
namespace Fixing
variable {E I A V : Type} [DecidableEq I] [DecidableEq A] [DecidableEq E] [DecidableEq V]
  [Fintype I] [Fintype A] {R T r d : ℕ}
  {G : Peel.Model E V} {s : Finset E} {read : E → Finset I} {pick : (I → A) → Finset E}
  {p : I → A → ℚ}

omit [DecidableEq V] in
theorem remainder (hp : Good p) (w : Fin r → E → ℚ)
    (hread : ∀ e ∈ s, Reads (chosen pick e) (read e)) (hR : ∀ e ∈ s, (read e).card ≤ R)
    (hT : ∀ i, (affected s read i).card ≤ T) (hpos : 0 < T*R)
    (hok : ∀ x, Peel.Matching G (pick x)) :
    ∃ S ⊆ s, Peel.Matching G S ∧
      ∃ D ⊆ s, D.card ≤ r*R*T^2 ∧ ∃ y : E → ℚ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧
        ∀ j, moment p s (chosen pick) (w j) - ∑ e ∈ S, w j e =
          ∑ e ∈ D, y e * w j e := by
  obtain ⟨q,hq,hm,B,hB,hpure⟩ := all_classes hp w hread hR hT hpos
  obtain ⟨x,hx⟩ := supported hq
  let D := B.biUnion (affected s read)
  have hD : D ⊆ s := by
    intro e he
    obtain ⟨_,_,ha⟩ := mem_biUnion.mp he
    exact (mem_filter.mp ha).1
  have hc : D.card ≤ r*R*T^2 := by
    rw [show r*R*T^2 = T*R*r*T by ring]
    exact (card_biUnion_le_card_mul B _ T (fun i _ => hT i)).trans (Nat.mul_le_mul_right _ hB)
  let y (e : E) := avg q (chosen pick e)
  have hy (e : E) : 0 ≤ y e ∧ y e ≤ 1 := hq.range (fun a => by
    unfold chosen
    split <;> norm_num)
  have hgood (e : E) (he : e ∈ s \ D) : y e = chosen pick e x := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    apply fixed_avg hq hx (hread e he)
    intro i hi
    exact hpure i (fun h => hn (mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨he,hi⟩⟩))
  let S := (s \ D).filter fun e => e ∈ pick x
  have hsub : S ⊆ pick x := fun _ he => (mem_filter.mp he).2
  refine ⟨S,Subset.trans (filter_subset _ _) sdiff_subset,
    fun e he f hf => hok x e (hsub he) f (hsub hf),D,hD,hc,y,hy,?_⟩
  intro j
  have heq : ∑ e ∈ S, w j e = ∑ e ∈ s \ D, y e * w j e := by
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    rw [hgood e he]
    simp [chosen]
  rw [← hm j,heq]
  change (∑ e ∈ s, y e * w j e) - _ = _
  rw [← sum_sdiff (f := fun e => y e * w j e) hD,add_sub_cancel_left]

variable [Fintype E]
theorem Sim.residual_moments {time : E → ℕ} {key : E → E} {p : Prob E} {pick : Selection E}
    (h : Sim G s time key s p pick) (hb : Peel.Bounded G s time key d (21*d^2))
    (hd : 2 ≤ d) (w : Fin r → E → ℚ) :
    ∃ S ⊆ s, Peel.Matching G S ∧
      ∃ D ⊆ s, D.card ≤ charge r d ∧ ∃ y : E → ℚ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧
        ∀ j, (∑ e ∈ s, G.z e * w j e)/2 - ∑ e ∈ S, w j e =
          ∑ e ∈ D, y e * w j e := by
  obtain ⟨read,hread,hR,hT⟩ := h.read_bounds hb
  have hd' : 0 < d := by omega
  have hp : 0 < d * radius d * radius d := by unfold radius; positivity
  obtain ⟨S,hS,hok,D,hD,hc,y,hy,hl⟩ := remainder h.good w hread hR hT hp h.valid
  refine ⟨S,hS,hok,D,hD,hc,y,hy,?_⟩
  intro j
  have he : moment p s (chosen pick) (w j) = (∑ e ∈ s, G.z e * w j e)/2 := by
    rw [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [h.half e he]
    ring
  rw [← he]
  exact hl j

end Fixing
