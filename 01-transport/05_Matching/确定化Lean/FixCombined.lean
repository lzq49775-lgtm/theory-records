import FixBridge

/-! The only extra premise here is the realization of marginals on small components. -/
open Finset
namespace Fixing
variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E]
  {G : Peel.Model E V} {s a : Finset E} {d n k r : ℕ}

def allowance (n r d : ℕ) : ℚ := (charge r d : ℚ) + 6*(n : ℚ)/d + 5*(r : ℚ)/2

theorem add_loss {x y z M : ℚ} (hd : 2 ≤ d)
    (h1 : 0 ≤ x-y ∧ (d : ℚ) * (x-y) ≤ (12*n + 5*d*r)*M)
    (h2 : 0 ≤ y/2-z ∧ y/2-z ≤ (charge r d : ℚ)*M) :
    0 ≤ x/2-z ∧ x/2-z ≤ allowance n r d * M := by
  have hp : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  constructor
  · linarith [h1.1,h2.1]
  apply le_of_mul_le_mul_left _ hp
  unfold allowance
  have he : (d : ℚ)*(6*(n : ℚ)/d) = 6*n := mul_div_cancel₀ _ hp.ne'
  linarith [h1.2,mul_le_mul_of_nonneg_left h2.2 hp.le,congrArg (fun q => q*M) he]

/-- Monotone simultaneous rounding with arbitrary nonnegative finite moment weights. -/
def Rounded (G : Peel.Model E V) (s : Finset E) (w : Fin r → E → ℚ)
    (M : Fin r → ℚ) (n d : ℕ) :=
  ∃ S ⊆ s, Peel.Matching G S ∧
    ∀ j, let loss := (∑ e ∈ s, G.z e * w j e)/2 - ∑ e ∈ S, w j e
         0 ≤ loss ∧ loss ≤ allowance n r d * M j

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem finish {H : Peel.Model E V} (hH : H.pts = G.pts) (ha : a ⊆ s) (hd : 2 ≤ d)
    (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hl : ∀ j, let loss := (∑ e ∈ s, G.z e * w j e) - ∑ e ∈ a, H.z e * w j e
              0 ≤ loss ∧ (d : ℚ) * loss ≤ (12*n + 5*d*r)*M j)
    (hmatch : ∃ S ⊆ a, Peel.Matching H S ∧
      ∀ j, let loss := (∑ e ∈ a, H.z e * w j e)/2 - ∑ e ∈ S, w j e
           0 ≤ loss ∧ loss ≤ (charge r d : ℚ)*M j) :
    Rounded G s w M n d := by
  obtain ⟨S,hS,hOK,hb⟩ := hmatch
  refine ⟨S,Subset.trans hS ha,?_,fun j => add_loss hd (hl j) (hb j)⟩
  unfold Peel.Matching at hOK ⊢
  rwa [hH] at hOK

/-- Direct application of Peel.structural. No pre-existing simulator is needed. -/
theorem from_small (hs : Peel.Feas G s) (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ M j ∧ ∀ e ∈ s, 0 ≤ w j e ∧ w j e ≤ M j)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d)
    (hl : ∀ H : Peel.Model E V, H.pts = G.pts → ∀ u ⊆ s,
      u.card ≤ d → Peel.Feas H u → Peel.HasHalf H u) :
    Rounded G s w M rows.card d := by
  obtain ⟨H,hH,a,ha,hfa,hdeg,⟨core,k,hk,ho,hc⟩,hm⟩ := Peel.structural hs w M hw rows hr hd
  refine finish hH ha hd w M hm (round_schedule hdeg ho hc hk hd w M ?_ ?_)
  · exact fun j => ⟨(hw j).1,fun e he => (hw j).2 e (ha he)⟩
  intro u hu huc
  have hua := Subset.trans hu ho.sub
  exact hl H hH u (Subset.trans hua ha) huc (hfa.sub hua)

end Fixing
