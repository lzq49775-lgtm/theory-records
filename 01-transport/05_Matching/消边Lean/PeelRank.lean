import PeelDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Restricting independent columns to any residual support. -/
open Finset
namespace Peel
variable {E V : Type} [DecidableEq V] {r n : ℕ}

def column (G : Model E V) (w : Fin r → E → ℚ) (t : Finset V) (e : E) :
    (↥t ⊕ Fin r) → ℚ
  | Sum.inl v => if v.val ∈ G.pts e then 1 else 0
  | Sum.inr i => w i e

def Full (G : Model E V) (w : Fin r → E → ℚ) (s : Finset E) (t : Finset V) :=
  LinearIndependent ℚ (fun e : ↥s => column G w t e)

def Sparse (G : Model E V) (s : Finset E) (n r : ℕ) :=
  s.card ≤ 3*n+r ∧ ∀ b ⊆ s, b.card ≤ (verts G b).card + r

variable {G : Model E V} {w : Fin r → E → ℚ} {s b : Finset E} {t : Finset V}

theorem Full.count (h : Full G w s t) : s.card ≤ t.card + r := by
  have ha := LinearIndependent.fintype_card_le_finrank h
  rw [Module.finrank_pi] at ha
  simpa using ha

theorem Full.restrict (h : Full G w s t) (hb : b ⊆ s) : Full G w b t := by
  let i (e : ↥b) : ↥s := ⟨e.val,hb e.property⟩
  have hinj : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun a : ↥s => a.val) h)
  exact LinearIndependent.comp h i hinj

theorem Full.localize (h : Full G w s t) : Full G w s (verts G s) := by
  unfold Full at *
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  apply h
  funext j
  rcases j with v | i
  · by_cases hv : v.val ∈ verts G s
    · have hi := congrFun hg (Sum.inl ⟨v.val,hv⟩)
      simpa [Finset.sum_apply, column] using hi
    · have ho (e : ↥s) : v.val ∉ G.pts e :=
        fun he => hv (mem_biUnion.mpr ⟨e.val,e.property,he⟩)
      simp [Finset.sum_apply, column, ho]
  · have hi := congrFun hg (Sum.inr i)
    simpa [Finset.sum_apply, column] using hi

/-- Both cardinal estimates follow from one independent-column certificate. -/
theorem support_sparse (h : Full G w s t)
    (ht : ∀ v ∈ t, ∑ e ∈ star G s v, G.z e = 1) (hn : ∑ e ∈ s, G.z e ≤ (n : ℚ)) :
    Sparse G s n r := by
  have htc : t.card ≤ 3*n := by
    have hq : (t.card : ℚ) ≤ 3*n := by linarith [tight_count G s t ht]
    exact_mod_cast hq
  exact ⟨h.count.trans (Nat.add_le_add_right htc _),fun _ hb => (h.restrict hb).localize.count⟩

/-- A row hitting set supplies the needed mass bound without assuming sparsity. -/
theorem row_cover (hs : Feas G s) (rows : Finset V)
    (hrows : ∀ e ∈ s, ∃ v ∈ rows, v ∈ G.pts e) :
    ∑ e ∈ s, G.z e ≤ (rows.card : ℚ) := by
  calc
    ∑ e ∈ s, G.z e ≤ ∑ v ∈ rows, ∑ e ∈ star G s v, G.z e := by
      rw [incidence]
      refine sum_le_sum fun e he => ?_
      obtain ⟨v,hv,hve⟩ := hrows e he
      have hp : 1 ≤ (rows.filter fun v => v ∈ G.pts e).card :=
        card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hve⟩⟩
      rw [nsmul_eq_mul]
      exact le_mul_of_one_le_left (G.pos e) (by exact_mod_cast hp)
    _ ≤ ∑ _ ∈ rows, (1 : ℚ) := sum_le_sum fun v _ => hs v
    _ = _ := by simp

end Peel
