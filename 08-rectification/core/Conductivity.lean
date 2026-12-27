import JoinRamp
import SmoothCurve
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The primitive used for the exact budget curve differentiates to a
C^1 conductivity with values between one and sixteen, including at
every band boundary. -/
namespace Diode.Bands.Quintic
noncomputable section
open Pattern

theorem bump_formula (x : ℝ) :
    8*slope x=240*(clamp x*(1-clamp x))^2 := by
  unfold slope Q
  ring

theorem bump_range (x : ℝ) : 0 ≤ 8*slope x ∧ 8*slope x ≤ 15 := by
  rw [bump_formula]
  have a : 0 ≤ clamp x := le_max_left _ _
  have b : clamp x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have p : 0 ≤ clamp x*(1-clamp x) := mul_nonneg a (sub_nonneg.mpr b)
  have q : clamp x*(1-clamp x) ≤ 1/4 := by linarith only [sq_nonneg (2*clamp x-1)]
  have l := mul_le_mul q q p (by norm_num)
  constructor
  · positivity
  linarith only [l]

theorem bump_left {x : ℝ} (h : x ≤ 0) : 8*slope x=0 := by
  rw [bump_formula,clamp,max_eq_left ((min_le_right _ _).trans h)]
  norm_num

theorem bump_right {x : ℝ} (h : 1 ≤ x) : 8*slope x=0 := by
  rw [bump_formula,clamp,min_eq_left h,max_eq_right zero_le_one]
  norm_num

def signal (f : ℝ → ℝ) (m : Bool) (a : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | i+1, x => signal f m a i x + if m=bit (i+1) then 0 else 8*f (x-(a+i))

variable (m : Bool) (a : ℝ) (n : ℕ) {x : ℝ}

theorem signal_tail (p : a+n ≤ x) : signal slope m a n x=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    push_cast at p
    have l : 1 ≤ x-(a+n) := by linarith only [p]
    rw [signal,ih (by linarith only [p]),bump_right l]
    split <;> ring

theorem signal_range (x : ℝ) : 0 ≤ signal slope m a n x ∧ signal slope m a n x ≤ 15 := by
  induction n with
  | zero => norm_num [signal]
  | succ n ih =>
    rw [signal]
    split
    · simpa using ih
    rcases le_total x (a+n) with g|g
    · rw [bump_left (sub_nonpos.mpr g),add_zero]
      exact ih
    rw [signal_tail m a n g,zero_add]
    exact bump_range _

theorem signal_deriv {f g : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (signal f m a n) (signal g m a n x) x := by
  induction n with
  | zero =>
    have z : signal f m a 0=(fun _ => 0) := by funext y;rfl
    rw [z,signal];exact hasDerivAt_const _ _
  | succ n ih =>
    have eq : signal f m a (n+1) =
        fun y => signal f m a n y+if m=bit (n+1) then 0 else 8*f (y-(a+n)) := by
      funext y;rfl
    rw [eq,signal]
    by_cases o : m=bit (n+1)
    · simp only [if_pos o,add_zero]
      exact ih
    simp only [if_neg o]
    have shift : HasDerivAt (fun y => y-(a+n)) 1 x :=
      (hasDerivAt_id' x).sub_const (a+n)
    have j := (df (x-(a+n))).comp x shift
    rw [mul_one] at j
    exact ih.add (j.const_mul 8)

theorem same : surplus m a n=signal ramp m a n := by
  induction n with
  | zero => funext x;rfl
  | succ n ih =>
    funext x
    rw [surplus,signal,ih]

def law (n : ℕ) (m : Bool) (x : ℝ) := 1+signal slope m (23*n) n x

theorem K_deriv (x : ℝ) : HasDerivAt (K n m) (law n m x) x := by
  have z : K n m = fun y => y+signal ramp m (23*n) n y := by
    funext y
    rw [K,same]
  rw [z]
  exact (hasDerivAt_id' x).add (signal_deriv m (23*n) n ramp_deriv x)

theorem law_deriv (x : ℝ) :
    HasDerivAt (law n m) (signal curvature m (23*n) n x) x :=
  (signal_deriv m (23*n) n slope_deriv x).const_add 1

theorem signal_cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (signal f m a n) := by
  induction n with
  | zero =>
    have z : signal f m a 0=fun _ => 0 := by funext y;rfl
    rw [z];exact continuous_const
  | succ n ih =>
    have e : signal f m a (n+1) =
        fun y => signal f m a n y+if m=bit (n+1) then 0 else 8*f (y-(a+n)) := by
      funext y;rfl
    rw [e]
    by_cases o : m=bit (n+1)
    · simp only [if_pos o,add_zero]
      exact ih
    simp only [if_neg o]
    exact ih.add (continuous_const.mul (hf.comp (continuous_id.sub continuous_const)))

theorem law_smooth : ContDiff ℝ 1 (law n m) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (law_deriv m n x).differentiableAt,?_⟩
  have e : deriv (law n m)=signal curvature m (23*n) n := by
    funext x
    exact (law_deriv m n x).deriv
  rw [e]
  apply signal_cont
  unfold curvature R clamp
  fun_prop

theorem certified : ContDiff ℝ 1 (law n m) ∧
    ∀ x, HasDerivAt (K n m) (law n m x) x ∧ 1 ≤ law n m x ∧ law n m x ≤ 16 := by
  refine ⟨law_smooth m n,fun x => ⟨K_deriv m n x,?_⟩⟩
  obtain ⟨l,r⟩ := signal_range m (23*n) n x
  unfold law
  constructor <;> linarith only [l,r]

end
end Diode.Bands.Quintic

