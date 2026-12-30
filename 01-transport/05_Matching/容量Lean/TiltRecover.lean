import TiltLoss

/-! Recovery from a single statistic. The same indicator X is used in all
columns. No post-compression feasibility of an intermediate LP is required. -/
open Finset
namespace Tilt
variable {E J : Type} [Fintype E] [Fintype J] (P : Data E J)

structure Matching (X : E → ℚ) : Prop where
  binary : ∀ e, X e = 0 ∨ X e = 1
  unique : ∀ j e f, X e = 1 → X f = 1 → P.r e j ≠ P.c j → P.r f j ≠ P.c j → e = f

def rem (X : E → ℚ) (j : J) := P.c j - ∑ e, X e * (P.c j - P.r e j)

theorem one_column {X : E → ℚ} (M : Matching P X) (j : J) (f : ℚ → ℚ) :
    f (rem P X j) = f (P.c j) - ∑ e, X e * (f (P.c j) - f (P.r e j)) ∧
    (rem P X j = P.c j ∨ ∃ e, rem P X j = P.r e j) := by
  by_cases h' : ∃ e, X e = 1 ∧ P.r e j ≠ P.c j
  · obtain ⟨e,he,hne⟩ := h'
    have hs (g : ℚ → ℚ) :
        (∑ i, X i * (g (P.c j) - g (P.r i j))) = g (P.c j) - g (P.r e j) := by
      rw [sum_eq_single_of_mem e (mem_univ e),he,one_mul]
      intro i _ hi
      rcases M.binary i with h0|h1
      · rw [h0,zero_mul]
      have hr : P.r i j = P.c j := by_contra fun hr => hi (M.unique j i e h1 he hr hne)
      rw [hr,sub_self,mul_zero]
    have hrem : rem P X j = P.r e j := by
      unfold rem
      rw [show (∑ i, X i * (P.c j - P.r i j)) = _ from hs id]
      simp
    exact ⟨by rw [hs,hrem]; ring,Or.inr ⟨e,hrem⟩⟩
  · have hs (g : ℚ → ℚ) : (∑ i, X i * (g (P.c j) - g (P.r i j))) = 0 := by
      apply sum_eq_zero
      intro i _
      rcases M.binary i with h0|h1
      · rw [h0,zero_mul]
      have hr : P.r i j = P.c j := by_contra fun hr => h' ⟨i,h1,hr⟩
      rw [hr,sub_self,mul_zero]
    have hrem : rem P X j = P.c j := by
      unfold rem
      rw [show (∑ i, X i * (P.c j - P.r i j)) = 0 from hs id, sub_zero]
    exact ⟨by rw [hs,hrem,sub_zero],Or.inl hrem⟩

theorem rem_pos {X : E → ℚ} (M : Matching P X) (hc : ∀ j, 0 ≤ P.c j) (j : J) :
    0 ≤ rem P X j := by
  rcases (one_column P M j id).2 with h'|⟨e,h'⟩
  · rw [h']; exact hc j
  · rw [h']; exact P.pos e j

theorem rem_total {X : E → ℚ} (M : Matching P X) (f : ℚ → ℚ) :
    total f (rem P X) = total f P.c - dot X (fun e => total f P.c - total f (P.r e)) := by
  simp only [total,dot,← sum_sub_distrib,mul_sum]
  rw [sum_comm (s := (univ : Finset E)), ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => (one_column P M j f).1

def quota (y X : E → ℚ) (A t u : ℚ) :=
  P.s + 2*A - dot y (h P t u) - dot X (d P t u)

theorem aligned {y X : E → ℚ} {A : ℚ} (M : Matching P X) (C : Cut P y A) :
    quota P y X A C.t C.u = total (mark C.t C.u) (rem P X) + slope P y A C.t C.u := by
  unfold quota slope d
  rw [rem_total P M]
  ring

theorem quota_pos {y X : E → ℚ} {A : ℚ} (M : Matching P X) (C : Cut P y A) :
    0 ≤ quota P y X A C.t C.u := by
  rw [aligned P M C]
  exact add_nonneg (sum_nonneg fun j _ => (mark_bounds C.lo C.hi _ _).1) C.ge

theorem value {y X : E → ℚ} {A : ℚ} (M : Matching P X) (C : Cut P y A) :
    quota P y X A C.t C.u * C.t + total (tail C.t) (rem P X) - (P.demand - dot X P.a)
      = pot P y A C.t + (dot y (z P C.t C.u) - dot X (z P C.t C.u)) := by
  have hw : w P C.t = fun e => (C.t * P.k e - P.a e) +
      (total (tail C.t) P.c - total (tail C.t) (P.r e)) := by
    funext e
    unfold w
    ring
  unfold quota pot z sigma
  rw [rem_total P M,hw]
  unfold h
  simp only [dot_add,dot_sub,dot_scale]
  ring

/-- It suffices to test the original linear inequalities at the knots.
In particular y may be a scaled feasible point of the nonnegative packing LP. -/
def Tests (y : E → ℚ) := ∀ t ∈ knots P, 0 ≤ t → dot y (w P t) ≤ sigma P t

theorem from_packing (x : E → ℚ) (hx : ∀ e, 0 ≤ x e) {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (feas : ∀ t ∈ knots P, 0 ≤ t → dot x (fun e => max (w P t e) 0) ≤ sigma P t) :
    Tests P (fun e => p*x e) := by
  intro t ht ht'
  refine le_trans (b := dot x (fun e => max (w P t e) 0)) ?_ (feas t ht ht')
  refine sum_le_sum fun e _ => ?_
  exact (mul_le_mul_of_nonneg_left (le_max_left _ (0:ℚ)) (mul_nonneg hp (hx e))).trans
    (mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hp' (hx e))
      (le_max_right _ _))

/-- One signed coordinate recovers the entire positive-part certificate. -/
theorem recover {y X : E → ℚ} {A : ℚ} (M : Matching P X) (C : Cut P y A)
    (D : Deletion y X A) (hk : Kept D (z P C.t C.u)) (hf : Tests P y)
    (l : ℚ) (hl : 0 ≤ l) :
    P.demand - dot X P.a ≤ quota P y X A C.t C.u * l + total (tail l) (rem P X) := by
  have hz := saved D _ hk (mul_nonneg (by decide : (0:ℚ) ≤ 2) C.nonneg)
    (z_lower P C.nonneg C.lo C.hi)
  have hv := value P M C
  unfold pot at hv
  have ht := hf C.t C.knot C.nonneg
  have hs : total (tail C.t) (rem P X) - (l-C.t)*total (mark C.t C.u) (rem P X)
      ≤ total (tail l) (rem P X) := by
    simp only [total,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun j _ => support C.lo C.hi _ _ _
  rw [aligned P M C] at hv ⊢
  linarith [C.comp,mul_nonneg hl C.ge]

end Tilt
