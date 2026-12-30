import SixFano
import TiltJoint
import TiltRatio

/-! Six colors are proved here for every small cubic subinstance, including
subinstances with parallel labels. Inputs require no colorability premise,
distribution oracle or precomputed matching. -/
open Finset
namespace Verified

variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {G : Peel.Model E V} {s : Finset E} {r d : ℕ}

theorem colors (mix : Peel.Mixed G s) (d : ℕ) : Fixing.Colorable G s d := by
  intro u hu _ hcu
  obtain ⟨col,hcol⟩ := mix
  exact Peel.sixColor G u ⟨col,fun e he => hcol e (hu he)⟩ hcu

variable [Fintype E]

/-- Arbitrary signed statistics, one common loss vector. -/
theorem signed_mixed (mix : Peel.Mixed G s) (hs : Peel.Feas G s) (w : Fin r → E → ℚ)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d) :
    ∃ S ⊆ s, Peel.Matching G S ∧ ∃ δ : E → ℚ,
      (∀ e ∈ s, 0 ≤ δ e) ∧
      (∑ e ∈ s, δ e ≤ Fixing.allowance rows.card r d) ∧
      ∀ j, (∑ e ∈ s, G.z e * w j e)/2 - ∑ e ∈ S, w j e = ∑ e ∈ s, δ e * w j e :=
  Fixing.signed hs w rows hr hd (colors mix d)

theorem rounded_mixed (mix : Peel.Mixed G s) (hs : Peel.Feas G s)
    (w : Fin r → E → ℚ) (M : Fin r → ℚ)
    (hw : ∀ j, 0 ≤ M j ∧ ∀ e ∈ s, 0 ≤ w j e ∧ w j e ≤ M j)
    (rows : Finset V) (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d) :
    Fixing.Rounded G s w M rows.card d :=
  Fixing.from_six hs w M hw rows hr hd (colors mix d)

open Tilt
variable {T J : Type} [Fintype J] [Fintype T]
  (P : T → Data E J) (Δ : T → ℚ) (fee : E → ℚ)

/-- Under the scalar block constraints, one matching works for all prefixes.
The actual fee inequality is attached to the sorted residual fill itself. -/
theorem mixed_block (mix : Peel.Mixed G s) (hs : Peel.Feas G s) (rows : Finset V)
    (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d) (col : J → V)
    (hcolmem : ∀ t e, e ∈ s → ∀ j, (P t).r e j ≠ (P t).c j → col j ∈ G.pts e)
    {A : ℚ} (hA : Fixing.allowance rows.card (Fintype.card T + 1) d ≤ A)
    (hc : ∀ t, dot (half s G.z) (P t).k ≤ (P t).s + 2*A)
    (ht : ∀ t, Tests (P t) (half s G.z)) (hΔ : ∀ t, 0 ≤ Δ t) (hf : ∀ e, 0 ≤ fee e) :
    ∃ C : ∀ t, Cut (P t) (half s G.z) A,
    ∃ S ⊆ s, Peel.Matching G S ∧ (∀ t, Tilt.Matching (P t) (ind S)) ∧
      ∀ (a : ℕ → ℚ) (q : T → ℕ) (b : J → ℚ),
        (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) → (∀ t, rem (P t) (ind S) = b) →
        (∀ t, pref a (q t) = (P t).demand - dot (ind S) (P t).a) →
        ∃ B : Sorted b, Packed P Δ fee C a q (ind S) B.b ∧
        ∀ (n : ℕ), (∀ t, q t ≤ n) →
        ∀ (f : ℕ → ℚ), (∀ i < n, 0 ≤ f i ∧ f i ≤ layer Δ q i) →
        ∀ (preCost preFirst : ℚ), preCost ≤ preFirst + dot (ind S) fee →
        preCost + (∑ i ∈ range n, f i * ((used a B.b (Fintype.card J) i).card : ℚ)) ≤
          (preFirst + ∑ i ∈ range n, f i) + dot Δ (fun t => (P t).s) -
          dot (half s G.z) (profit P Δ fee) + 4*A*(∑ t, Δ t) := by
  obtain ⟨C,S,hS,hm,hg,hr'⟩ :=
    signed_bridge P Δ fee hs rows hr hd (colors mix d) col hcolmem hA hc ht hΔ hf
  refine ⟨C,S,hS,hm,hg,?_⟩
  intro a q b ha hb hrem hpre
  obtain ⟨B,hp⟩ := hr' a q b ha hb hrem hpre
  exact ⟨B,hp,actual_cost P Δ fee C a q B.b hp⟩

end Verified
