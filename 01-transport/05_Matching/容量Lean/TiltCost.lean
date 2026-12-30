import TiltRecover

/-! One additional signed coordinate controls the entire block payment. -/
open Finset
namespace Tilt
variable {E J T : Type} [Fintype E] [Fintype J] [Fintype T]

theorem swap (v : E → ℚ) (Δ : T → ℚ) (f : T → E → ℚ) :
    dot v (fun e => dot Δ (fun i => f i e)) = dot Δ (fun i => dot v (f i)) := by
  simp only [dot,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable (P : T → Data E J) (Δ : T → ℚ) (fee : E → ℚ)
variable {y X : E → ℚ} {A : ℚ} (C : ∀ i, Cut (P i) y A)

def profit (e : E) := dot Δ (fun i => (P i).k e) - fee e
def payStat (e : E) := dot Δ (fun i => d (P i) (C i).t (C i).u e) - fee e
def quotas (X : E → ℚ) (i : T) := quota (P i) y X A (C i).t (C i).u

theorem pay_bound (hd : ∀ i, 0 ≤ Δ i) (hf : ∀ e, 0 ≤ fee e) (e : E) :
    payStat P Δ fee C e ≤ 2*∑ i, Δ i := by
  unfold payStat
  refine (sub_le_self _ (hf e)).trans ?_
  rw [mul_comm, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (d_bounds (P i) (t := (C i).t) (C i).lo (C i).hi e).2 (hd i)

theorem price_identity (X : E → ℚ) :
    dot Δ (quotas P C X) + dot X fee =
      dot Δ (fun i => (P i).s) + 2*A*(∑ i, Δ i) - dot y (profit P Δ fee) +
      (dot y (payStat P Δ fee C) - dot X (payStat P Δ fee C)) := by
  have hp (v : E → ℚ) :
      dot v (profit P Δ fee) = dot Δ (fun i => dot v (P i).k) - dot v fee := by
    unfold profit
    rw [dot_sub,swap v Δ (fun i => (P i).k)]
  have hg (v : E → ℚ) :
      dot v (payStat P Δ fee C) =
        dot Δ (fun i => dot v (d (P i) (C i).t (C i).u)) - dot v fee := by
    unfold payStat
    rw [dot_sub,swap v Δ (fun i => d (P i) (C i).t (C i).u)]
  have hu : dot Δ (fun _ => 2*A) = 2*A*(∑ i, Δ i) := by
    rw [dot,← sum_mul,mul_comm]
  rw [hp,hg,hg]
  unfold quotas quota h
  simp only [dot_sub,dot_add,hu]
  ring

theorem block_bound (hd : ∀ i, 0 ≤ Δ i) (hf : ∀ e, 0 ≤ fee e)
    (D : Deletion y X A) (hg : Kept D (payStat P Δ fee C))
    (extra : T → ℚ) (he : ∀ i, extra i ≤ quotas P C X i) :
    dot Δ extra + dot X fee ≤ dot Δ (fun i => (P i).s) - dot y (profit P Δ fee) +
      4*A*(∑ i, Δ i) := by
  have hp : dot Δ extra ≤ dot Δ (quotas P C X) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (hd i)
  have hu : 0 ≤ ∑ i, Δ i := sum_nonneg fun i _ => hd i
  have hl := lost D _ hg (mul_nonneg (by decide : (0:ℚ) ≤ 2) hu) (pay_bound P Δ fee C hd hf)
  linarith [price_identity P Δ fee C X]

end Tilt
