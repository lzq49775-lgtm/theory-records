import TiltMain
import Mathlib.Data.Fintype.Option

/-! Explicit Fin-indexed interface to half-marginal matching rounders.
The implication is parametric in the rounding algorithm. -/
open Finset
namespace Tilt
variable {E T J : Type} [Fintype T] [Fintype J] [Fintype E] [DecidableEq E]

def half (s : Finset E) (x : E → ℚ) (e : E) := if e ∈ s then x e/2 else 0
def ind (S : Finset E) (e : E) : ℚ := if e ∈ S then 1 else 0

theorem half_sum (s : Finset E) (x v : E → ℚ) :
    dot (half s x) v = (∑ e ∈ s, x e * v e)/2 := by
  unfold dot half
  rw [div_eq_mul_inv (∑ e ∈ s, x e * v e),sum_mul]
  have he : (univ.filter fun e => e ∈ s) = s := by ext e; simp
  simp only [ite_mul,zero_mul,← sum_filter,he]
  exact sum_congr rfl fun e _ => by ring

theorem ind_sum (S : Finset E) (v : E → ℚ) :
    dot (ind S) v = ∑ e ∈ S, v e := by
  unfold dot ind
  have he : (univ.filter fun e => e ∈ S) = S := by ext e; simp
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,he]

variable (P : T → Data E J) (Δ : T → ℚ) (fee : E → ℚ)
variable {y : E → ℚ} {A : ℚ} (C : ∀ i, Cut (P i) y A)

def family : Option T → E → ℚ
  | none => payStat P Δ fee C
  | some t => z (P t) (C t).t (C t).u

noncomputable def coords := (Fintype.equivFinOfCardEq (α := Option T)
  (show Fintype.card (Option T) = Fintype.card T + 1 by simp))

noncomputable def statistics (i : Fin (Fintype.card T + 1)) : E → ℚ :=
  family P Δ fee C ((coords (T := T)).symm i)

theorem unpack (s S : Finset E) (x δ : E → ℚ) (hy : y = half s x)
    (hpos : ∀ e ∈ s, 0 ≤ δ e) (hm : ∑ e ∈ s, δ e ≤ A)
    (he : ∀ i, (∑ e ∈ s, x e * statistics P Δ fee C i e)/2 -
      ∑ e ∈ S, statistics P Δ fee C i e = ∑ e ∈ s, δ e * statistics P Δ fee C i e) :
    ∃ D : Deletion y (ind S) A,
      (∀ t, Kept D (z (P t) (C t).t (C t).u)) ∧ Kept D (payStat P Δ fee C) := by
  let D : Deletion y (ind S) A :=
    ⟨fun e => if e ∈ s then δ e else 0,fun e => by dsimp only; split; exact hpos _ ‹_›; exact le_rfl,
      by simpa [← sum_filter] using hm⟩
  have hk (i : Option T) : Kept D (family P Δ fee C i) := by
    unfold Kept
    rw [show dot y (family P Δ fee C i) = dot (half s x) (family P Δ fee C i) from congrArg (fun u => dot u (family P Δ fee C i)) hy,
      half_sum,ind_sum]
    have h := he (coords i)
    simp only [statistics,Equiv.symm_apply_apply] at h
    rw [h]
    simp [D,dot,ite_mul,← sum_filter]
  exact ⟨D,fun t => hk (some t),hk none⟩

end Tilt
