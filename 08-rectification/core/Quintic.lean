import Alternating

/-! Exact primitives for a smooth realization. The quintic ramp is
constant outside [0,1]. Its interior derivative is 30 x^2 (1-x)^2.
Monotonicity is proved here by a polynomial secant identity. -/
namespace Diode.Bands.Quintic
noncomputable section
open Wide Pattern

def P (x : ℝ) : ℝ := 10*x^3-15*x^4+6*x^5
def clamp (x : ℝ) : ℝ := max 0 (min 1 x)
def ramp (x : ℝ) := P (clamp x)

theorem secant {x y : ℝ} (a : 0 ≤ x) (o : x ≤ y) (b : y ≤ 1) : P x ≤ P y := by
  let U := x*(1-x)
  let V := y*(1-y)
  let R := x*(1-y)+y*(1-x)
  have s : P y-P x=(y-x)*(6*U^2+6*V^2+3*(U+V)*R+R^2+2*U*V) := by
    unfold U V R P
    ring
  have g : 0 ≤ U := mul_nonneg a (sub_nonneg.mpr (o.trans b))
  have h : 0 ≤ V := mul_nonneg (a.trans o) (sub_nonneg.mpr b)
  have t : 0 ≤ R := add_nonneg (mul_nonneg a (sub_nonneg.mpr b))
    (mul_nonneg (a.trans o) (sub_nonneg.mpr (o.trans b)))
  apply sub_nonneg.mp
  rw [s]
  exact mul_nonneg (sub_nonneg.mpr o) (by positivity)

theorem monotone : Monotone ramp := by
  intro x y h
  exact secant (le_max_left _ _) (max_le_max le_rfl (min_le_min le_rfl h))
    (max_le zero_le_one (min_le_left _ _))

theorem on_left {x : ℝ} (l : x ≤ 0) : ramp x=0 := by
  rw [ramp,clamp,max_eq_left ((min_le_right _ _).trans l)]
  norm_num [P]

theorem on_right {x : ℝ} (r : 1 ≤ x) : ramp x=1 := by
  rw [ramp,clamp,min_eq_left r,max_eq_right zero_le_one]
  norm_num [P]

def surplus (m : Bool) (a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i+1, x => surplus m a i x + if m=bit (i+1) then 0 else 8*ramp (x-(a+i))

variable (m : Bool) (a : ℝ) (n : ℕ) {x y : ℝ}

theorem increases : Monotone (surplus m a n) := by
  intro x y o
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [surplus,surplus]
    apply add_le_add ih
    split
    · exact le_rfl
    exact mul_le_mul_of_nonneg_left (monotone (sub_le_sub_right o _)) (by norm_num)

theorem before (p : x ≤ a) : surplus m a n x=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have l : x-(a+n) ≤ 0 := by linarith only [p,Nat.cast_nonneg (α:=ℝ) n]
    rw [surplus,ih,on_left l]
    split <;> ring

theorem beyond (p : a+n ≤ x) : surplus m a n x=8*(highs m n:ℝ) := by
  induction n with
  | zero =>
    have z : highs m 0=0 := by cases m <;> rfl
    rw [surplus,z];norm_num
  | succ n ih =>
    push_cast at p
    have l : 1 ≤ x-(a+n) := by linarith only [p]
    rw [surplus,ih (by linarith only [p]),on_right l,high_step,Nat.cast_add]
    split <;> push_cast <;> ring

theorem endpoint {i : ℕ} (hi : i ≤ n) :
    surplus m a n (a+i)=8*(highs m i:ℝ) := by
  induction n with
  | zero =>
    have z : i=0 := by omega
    subst i;exact beyond m a 0 le_rfl
  | succ n ih =>
    rcases hi.eq_or_lt with z|z
    · subst i;exact beyond m a (n+1) le_rfl
    have o : i ≤ n := by omega
    have l : a+i-(a+n) ≤ 0 := sub_nonpos.mpr (add_le_add le_rfl (by exact_mod_cast o))
    rw [surplus,ih o,on_left l]
    split <;> ring

end
end Diode.Bands.Quintic

