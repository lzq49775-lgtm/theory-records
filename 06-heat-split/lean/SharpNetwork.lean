import SharpDomain
import TubeRealization
import Continuity

/-! A fixed two-branch network at each positive parameter proves the
matching lower bound for strict equipment. -/
noncomputable section
namespace Sharp
open Gain Three Filter
open scoped Topology

variable {q y a m e : ℝ}

/-- An even smaller class. X and Y are prescribed across the approximating
family. Only the equipment and its inlet data vary. -/
def fixedGains (q y : ℝ) : Set ℝ :=
  {g | ∃ (s : Initial Bool) (Y : Bool → ℝ),
    (∀ i, (s.b i).length = 3) ∧ s.c = 1 ∧
    s.X true = hiRate q ∧ Y true = loRate q ∧
    s.X false = loRate y ∧ Y false = hiRate y ∧
    (∀ i w, min (s.X i) (Y i) ≤ w → feasible (s.b i) w) ∧
    Y ∈ domain s.b s.X ∧ value s Y = g}

theorem fixed_subset (h : Exact q y a m) : fixedGains q y ⊆ twoGains := by
  rintro g ⟨s,Y,hl,hc,h1,h2,h3,h4,hf,hy,hg⟩
  refine ⟨s,Y,hl,hc,?_,?_,hf,hy,hg⟩
  · rw [h1,h2]; exact (rate_facts h.q_pos h.q_lt).2.2
  · rw [h4,h3]; exact (rate_facts h.y_pos h.y_lt).2.2

/-- Witness with six finite exchangers. The equipment is fixed throughout
a transfer. The parameter e indexes different networks. -/
theorem physical_profile (h : Exact q y a m) (he : 0 < e) (heb : e < 1)
    (hd : 0 < donorScore q e) (hr : 0 < recvScore e) :
    profile q y e ∈ fixedGains q y := by
  obtain ⟨D,hD⟩ := realize h.q_pos h.q_lt (sub_pos.mpr heb)
    (by linarith only [he]) he heb (inv_pos.mpr hd)
  obtain ⟨R,hR⟩ := realize h.y_pos h.y_lt he heb he heb (inv_pos.mpr hr)
  have hq := rate_facts h.q_pos h.q_lt
  have hy := rate_facts h.y_pos h.y_lt
  let b : Bool → List Tube := fun i => if i then D else R
  let X : Bool → ℝ := fun i => if i then hiRate q else loRate y
  let Y : Bool → ℝ := fun i => if i then loRate q else hiRate y
  have hl : ∀ i, (b i).length = 3 := by
    intro i
    cases i
    · exact hR.length
    · exact hD.length
  have hf : ∀ i w, min (X i) (Y i) ≤ w → feasible (b i) w := by
    intro i
    cases i
    · simpa [b,X,Y,min_eq_left hy.2.1.le] using hR.safe
    · simpa [b,X,Y,min_eq_right hq.2.1.le] using hD.safe
  have hs : ∀ i, score (model b i) (X i) = 1 := by
    intro i
    cases i
    · exact hR.atLow.2.trans (inv_mul_cancel₀ hr.ne')
    · exact hD.atHigh.2.trans (inv_mul_cancel₀ hd.ne')
  let s : Initial Bool := ⟨b,X,1,by simp [hl],fun i => hf i _ (min_le_left _ _),hs⟩
  refine ⟨s,Y,hl,rfl,rfl,rfl,rfl,rfl,hf,⟨?_,fun i => hf i _ (min_le_right _ _)⟩,?_⟩
  · change (∑ i, Y i) = ∑ i, X i
    simp [Fintype.sum_bool,X,Y]
    linarith only [hq.2.2,hy.2.2]
  · have hx : total (model s.b) s.X = donorBase q e + recvBase y e := by
      change total (model b) X = _
      simp only [total,Fintype.sum_bool,model,b,X,if_true,Bool.false_eq_true,if_false,
        hD.atHigh.1,hR.atLow.1]
      unfold donorBase recvBase
      ring
    have hz : total (model s.b) Y-total (model s.b) s.X =
        recvChange y e-donorChange q e := by
      rw [hx]
      change total (model b) Y-_ = _
      simp only [total,Fintype.sum_bool,model,b,Y,if_true,Bool.false_eq_true,if_false,
        hD.atLow.1,hR.atHigh.1]
      unfold recvChange donorChange donorBase recvBase
      ring
    unfold value profile
    rw [hz,hx]

theorem approximate_fixed (h : Exact q y a m) {β : ℝ} (hb : β < a) :
    ∃ g ∈ fixedGains q y, β < g := by
  have hl := (profile_limit h).eventually (lt_mem_nhds hb)
  obtain ⟨e,hg,h1,h2,h3,h4⟩ := (hl.and (positive_near h)).exists
  exact ⟨_,physical_profile h h1 h2 h3 h4,hg⟩

theorem fixed_rates (h : Exact q y a m) : IsLUB (fixedGains q y) a := by
  refine ⟨fun _ hg => bound h (two_subset (fixed_subset h hg)),?_⟩
  intro β hb
  by_contra! hbad
  obtain ⟨g,hg,hg'⟩ := approximate_fixed h hbad
  exact (not_lt.mpr (hb hg)) hg'

theorem approximate (h : Exact q y a m) {β : ℝ} (hb : β < a) :
    ∃ g ∈ twoGains, β < g := by
  obtain ⟨g,hg,hg'⟩ := approximate_fixed h hb
  exact ⟨g,fixed_subset h hg,hg'⟩

/-- A single least upper bound for the two-branch subclass, the full
finite-network class, and the optimization of each fixed network. -/
theorem sharp (h : Exact q y a m) :
    IsLUB twoGains a ∧ IsLUB gains a ∧ IsLUB bestGains a := by
  have ht : IsLUB twoGains a :=
    ⟨fun _ hg => bound h (two_subset hg),
     fun _ hb => (fixed_rates h).2 (fun _ hg => hb (fixed_subset h hg))⟩
  have hall : IsLUB gains a := ⟨bound h,fun _ hb => ht.2 (fun _ hg => hb (two_subset hg))⟩
  refine ⟨ht,hall,best_bound h,?_⟩
  intro β hb
  apply hall.2
  intro g hg
  obtain ⟨G,hG,hle⟩ := dominates hg
  exact hle.trans (hb hG)

theorem sharp_values (h : Exact q y a m) :
    sSup twoGains = a ∧ sSup gains = a ∧ sSup bestGains = a := by
  obtain ⟨g,hg,_⟩ := approximate h h.a_pos
  obtain ⟨G,hG,_⟩ := dominates (two_subset hg)
  obtain ⟨ht,ha,hb⟩ := sharp h
  exact ⟨ht.csSup_eq ⟨g,hg⟩,ha.csSup_eq ⟨g,two_subset hg⟩,hb.csSup_eq ⟨G,hG⟩⟩

theorem numerical_sharp :
    0.037522961565497538778715660505 < sSup bestGains ∧
    sSup bestGains < 0.037522961565497538778715660506 := by
  obtain ⟨_,_,_,_,h,hb⟩ := Three.existence
  rw [(sharp_values h).2.2]
  exact hb.a_box

end Sharp
