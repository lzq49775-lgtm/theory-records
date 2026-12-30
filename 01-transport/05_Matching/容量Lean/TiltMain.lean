import TiltCost
import TiltFlow

/-! Simultaneous capacity recovery and payment. All retained coordinates are
shown explicitly. The row list omits preassigned rows. -/
open Finset
namespace Tilt

variable {E J T : Type} [Fintype E] [Fintype J] [Fintype T]
variable (P : T → Data E J) (Δ : T → ℚ) (fee : E → ℚ)
variable {y X : E → ℚ} {A : ℚ} (C : ∀ i, Cut (P i) y A)
variable (a : ℕ → ℚ) (r : T → ℕ)

def limits (X : E → ℚ) (i : T) := min ⌈quotas P C X i⌉₊ (Fintype.card J)

structure Packed (X : E → ℚ) (b : ℕ → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ flow a b i j
  rows : ∀ t i, i < r t → ∑ j ∈ range (Fintype.card J), flow a b i j = a i
  cols : ∀ t j, ∑ i ∈ range (r t), flow a b i j ≤ b j
  cap : ∀ t, pref a (r t) ≤ pref b (limits P C X t)
  uses : ∀ t i j, i < r t → 0 < flow a b i j → j < limits P C X t
  charged : ∀ t, (extras a b (Fintype.card J) (r t) : ℚ) ≤ quotas P C X t
  payment : dot Δ (fun t => (extras a b (Fintype.card J) (r t) : ℚ)) + dot X fee ≤
    dot Δ (fun t => (P t).s) - dot y (profit P Δ fee) + 4*A*(∑ t, Δ t)

/-- The cut C is chosen before compression. There is a single signed
coordinate z per prefix and one additional coordinate payStat per block. -/
theorem pack (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ Δ i) (hf : ∀ e, 0 ≤ fee e)
    (M : ∀ t, Matching (P t) X) (H : ∀ t, Tests (P t) y)
    (D : Deletion y X A)
    (hz : ∀ t, Kept D (z (P t) (C t).t (C t).u)) (hg : Kept D (payStat P Δ fee C))
    (b : J → ℚ) (hb : ∀ j, 0 ≤ b j) (hb' : ∀ t, rem (P t) X = b)
    (hr : ∀ t, pref a (r t) = (P t).demand - dot X (P t).a) :
    ∃ B : Sorted b, Packed P Δ fee C a r X B.b := by
  obtain ⟨B⟩ := sort_exists b hb
  have htop (t : T) : pref a (r t) ≤ pref B.b (limits P C X t) := by
    unfold limits
    apply to_integer B _ (Nat.le_ceil (quotas P C X t))
    intro l hl
    rw [hr,← hb' t]
    exact recover (P t) (M t) (C t) D (hz t) (H t) l hl
  have full (t : T) : pref a (r t) ≤ pref B.b (Fintype.card J) :=
    (htop t).trans (pref_mono B.pos (min_le_right _ _))
  have he (t : T) : (extras a B.b (Fintype.card J) (r t) : ℚ) ≤ quotas P C X t := by
    have hx := extra_limit ha B.pos (k := ⌈quotas P C X t⌉₊) (htop t)
    exact (Nat.cast_le.mpr hx).trans (ceiling_cost (quota_pos (P t) (M t) (C t)))
  exact ⟨B,flow_nonneg ha B.pos,fun t _ hi => row_exact ha (full t) hi,
    fun t j => col_capacity B.pos a (r t) j,htop,
    fun t _ _ hi hf' => prefix_used ha B.pos (htop t) hi hf',he,
    block_bound P Δ fee C hd hf D hg _ he⟩

end Tilt
