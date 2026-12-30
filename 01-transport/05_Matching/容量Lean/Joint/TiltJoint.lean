import FixSigned
import TiltSigned
import TiltRows

/-! Bridge from the finite graph rounding theorem to a concrete sorted fill.
The only graph-coloring hypothesis here is the one in Fixing.signed. -/
open Finset
namespace Tilt
variable {T J E V : Type} [Fintype E] [Fintype J] [Fintype T]
  [DecidableEq E] [DecidableEq V]
  {G : Peel.Model E V} {s S : Finset E} {d : ℕ}

omit [Fintype E] [DecidableEq V] in
theorem graph_matching (P : Data E J) (hS : S ⊆ s) (hm : Peel.Matching G S)
    (col : J → V) (hcol : ∀ e, e ∈ s → ∀ j, P.r e j ≠ P.c j → col j ∈ G.pts e) :
    Matching P (ind S) := by
  have hmem (e : E) (he : ind S e = 1) : e ∈ S := by
    by_contra h
    simp [ind,h] at he
  constructor
  · intro e
    by_cases he : e ∈ S <;> simp [ind,he]
  · intro j e f he hf hce hcf
    have he' := hmem e he
    have hf' := hmem f hf
    by_contra hne
    exact disjoint_left.mp (hm e he' f hf' hne)
      (hcol e (hS he') j hce) (hcol f (hS hf') j hcf)

variable (P : T → Data E J) (Δ : T → ℚ) (fee : E → ℚ)

def BlockResult (G : Peel.Model E V) (s : Finset E) (A : ℚ) : Prop :=
  ∃ C : ∀ t, Cut (P t) (half s G.z) A,
  ∃ S ⊆ s, Peel.Matching G S ∧ (∀ t, Matching (P t) (ind S)) ∧
    ∀ (a : ℕ → ℚ) (r : T → ℕ) (b : J → ℚ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) → (∀ t, rem (P t) (ind S) = b) →
      (∀ t, pref a (r t) = (P t).demand - dot (ind S) (P t).a) →
      ∃ B : Sorted b, Packed P Δ fee C a r (ind S) B.b

/-- Choose the knot before compression, then call the signed rounder once
on precisely card(T) + 1 coordinates. -/
theorem signed_bridge (hs : Peel.Feas G s) (rows : Finset V)
    (hr : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) (hd : 2 ≤ d)
    (hcol : Fixing.Colorable G s d) (col : J → V)
    (hcolmem : ∀ t e, e ∈ s → ∀ j, (P t).r e j ≠ (P t).c j → col j ∈ G.pts e)
    {A : ℚ} (hA : Fixing.allowance rows.card (Fintype.card T + 1) d ≤ A)
    (hc : ∀ t, dot (half s G.z) (P t).k ≤ (P t).s + 2*A)
    (ht : ∀ t, Tests (P t) (half s G.z)) (hΔ : ∀ t, 0 ≤ Δ t) (hf : ∀ e, 0 ≤ fee e) :
    BlockResult P Δ fee G s A := by
  let C : ∀ t, Cut (P t) (half s G.z) A :=
    fun t => Classical.choice (choose (P t) (half s G.z) A (hc t))
  obtain ⟨S,hS,hm,δ,hpos,hb,he⟩ :=
    Fixing.signed hs (statistics P Δ fee C) rows hr hd hcol
  have hM := fun t => graph_matching (P t) hS hm col (hcolmem t)
  obtain ⟨D,hz,hg⟩ := unpack P Δ fee C s S G.z δ rfl hpos (hb.trans hA) he
  refine ⟨C,S,hS,hm,hM,?_⟩
  intro a r b ha hb' hrem hpre
  exact pack P Δ fee C a r ha hΔ hf hM ht D hz hg b hb' hrem hpre

end Tilt
