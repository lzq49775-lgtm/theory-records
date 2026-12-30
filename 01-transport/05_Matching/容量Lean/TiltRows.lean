import TiltMain

/-! Convert cumulative edge counts to the actual cost at arbitrary row prices
bounded above by their layer prices. The extra preassignment payment is an
explicit hypothesis. -/
open Finset
namespace Tilt
variable {T E J : Type} [Fintype T] [Fintype E] [Fintype J]

def layer (Δ : T → ℚ) (r : T → ℕ) (i : ℕ) := ∑ t, if i < r t then Δ t else 0

theorem difference_prices (Δ : T → ℚ) (r : T → ℕ) (n : ℕ) (hn : ∀ t, r t ≤ n)
    (v : ℕ → ℕ) :
    (∑ i ∈ range n, layer Δ r i * (v i : ℚ)) =
      dot Δ (fun t => ((∑ i ∈ range (r t), v i : ℕ) : ℚ)) := by
  unfold layer dot
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have he : ∑ i ∈ range (r t), (if i < r t then Δ t else 0) * (v i : ℚ) =
      ∑ i ∈ range n, (if i < r t then Δ t else 0) * (v i : ℚ) := by
    apply sum_subset (range_mono (hn t))
    intro i _ hi
    simp [mt mem_range.mpr hi]
  rw [← he, Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]

theorem first_edges (f : ℕ → ℚ) (v : ℕ → ℕ) (Δ : T → ℚ) (r : T → ℕ)
    (n : ℕ) (hn : ∀ t, r t ≤ n)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i ≤ layer Δ r i) :
    ∑ i ∈ range n, f i * (v i : ℚ) ≤
      (∑ i ∈ range n, f i) + dot Δ (fun t => ((∑ i ∈ range (r t), (v i-1) : ℕ) : ℚ)) := by
  rw [← difference_prices Δ r n hn (fun i => v i - 1),← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hlo,hhi⟩ := hf i (mem_range.mp hi)
  have h : (v i : ℚ) ≤ 1 + ((v i-1:ℕ) : ℚ) := by exact_mod_cast (by omega : v i ≤ 1+(v i-1))
  have hp : 0 ≤ ((v i-1:ℕ) : ℚ) := by positivity
  linarith [mul_le_mul_of_nonneg_left h hlo,mul_le_mul_of_nonneg_right hhi hp]

variable (P : T → Data E J) (Δ : T → ℚ) (fee : E → ℚ)
variable {y X : E → ℚ} {A : ℚ} (C : ∀ i, Cut (P i) y A)
variable (a : ℕ → ℚ) (r : T → ℕ) (b : ℕ → ℚ)

/-- This is an inequality for the exhibited matrix, not for an LP fractional
column count. The actual extra charge on the preallocated rows is bounded by
the fee of the chosen stars. -/
theorem actual_cost (H : Packed P Δ fee C a r X b)
    (n : ℕ) (hn : ∀ t, r t ≤ n) (f : ℕ → ℚ)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i ≤ layer Δ r i)
    (preCost preFirst : ℚ) (hp : preCost ≤ preFirst + dot X fee) :
    preCost + (∑ i ∈ range n, f i * ((used a b (Fintype.card J) i).card : ℚ)) ≤
      (preFirst + ∑ i ∈ range n, f i) + dot Δ (fun t => (P t).s) -
      dot y (profit P Δ fee) + 4*A*(∑ t, Δ t) := by
  have ha := first_edges f (fun i => (used a b (Fintype.card J) i).card) Δ r n hn hf
  have hh := H.payment
  unfold extras at hh
  linarith

end Tilt
