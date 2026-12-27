import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Positive relaxation modes. A period is one unit of time. In this file a branch
has unit DC gain. The conversion to a junction rise is multiplication of the
weighted response by the on-power and the total DC thermal resistance. -/

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PulseThermal

abbrev OpenUnit := Ioo (0 : ℝ) 1
abbrev UnitSeg := Icc (0 : ℝ) 1

/-- One-period decay for time constant τ and period T. -/
def decay (T τ : ℝ) : ℝ := Real.exp (-T / τ)

theorem decay_mem {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ) : decay T τ ∈ OpenUnit :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hT) hτ)⟩

theorem decay_scale (T τ s : ℝ) : decay (s * T) τ = decay T τ ^ s := by
  unfold decay
  rw [← Real.exp_mul]
  congr 1
  ring

theorem decay_realizable {T x : ℝ} (hT : 0 < T) (hx : x ∈ OpenUnit) :
    ∃ τ : ℝ, 0 < τ ∧ decay T τ = x := by
  have hlog := Real.log_neg hx.1 hx.2
  refine ⟨-T / Real.log x, div_pos_of_neg_of_neg (by linarith) hlog, ?_⟩
  unfold decay
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (neg_ne_zero.mpr hT.ne'), Real.exp_log hx.1]

/-- Continuous extension of (1 - x^d)/(1 - x) at infinite time constant. -/
def kernel (d : ℝ) : ℝ → ℝ :=
  Function.update (fun x : ℝ => (x ^ d - 1) / (x - 1)) 1 d

@[simp] theorem kernel_one (d : ℝ) : kernel d 1 = d := by simp [kernel]

theorem kernel_formula {x : ℝ} (d : ℝ) (hx : x ≠ 1) :
    kernel d x = (1 - x ^ d) / (1 - x) := by
  unfold kernel
  rw [Function.update_of_ne hx, ← neg_sub (x ^ d), ← neg_sub x, neg_div_neg_eq]

@[simp] theorem kernel_zero {d : ℝ} (hd : 0 < d) : kernel d 0 = 1 := by
  simp [kernel_formula d zero_ne_one, Real.zero_rpow hd.ne']

theorem continuous_kernel {d : ℝ} (hd : 0 < d) : Continuous (kernel d) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 1
  · subst x
    have ht := (Real.hasDerivAt_rpow_const (p := d) (x := 1) (Or.inl one_ne_zero)).continuousAt_div
    simpa only [Real.one_rpow, mul_one, kernel] using ht
  · have hq : ContinuousAt (fun y : ℝ => (1 - y ^ d) / (1 - y)) x :=
      (continuousAt_const.sub (Real.continuous_rpow_const hd.le).continuousAt).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr (Ne.symm h))
    exact hq.congr (by
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      exact (kernel_formula d hy).symm)

theorem kernel_bounds {d x : ℝ} (hd : d ∈ OpenUnit) (hx : x ∈ OpenUnit) :
    0 < kernel d x ∧ kernel d x < 1 := by
  rw [kernel_formula d hx.2.ne]
  have hp := sub_pos.mpr hx.2
  exact ⟨div_pos (sub_pos.mpr (Real.rpow_lt_one hx.1.le hx.2 hd.1)) hp,
    (div_lt_one hp).mpr (sub_lt_sub_left (Real.self_lt_rpow_of_lt_one hx.1 hx.2 hd.2) _)⟩

/-- Exact segment maps for the normalized linear RC branch, with elapsed
time expressed as a fraction of the period. -/
def heating (x s u : ℝ) : ℝ := 1 - (1 - u) * x ^ s
def cooling (x s u : ℝ) : ℝ := u * x ^ s

theorem segment_order {x u s t : ℝ} (hx : x ∈ OpenUnit) (hu : u ∈ UnitSeg) (hst : s ≤ t) :
    heating x s u ≤ heating x t u ∧ cooling x t u ≤ cooling x s u := by
  have h := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hst
  exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu.2)) _,
    mul_le_mul_of_nonneg_left h hu.1⟩

def nextPeak (x d u : ℝ) := heating x d (cooling x (1 - d) u)

theorem nextPeak_eq {x : ℝ} (hx : 0 < x) (d u : ℝ) :
    nextPeak x d u = 1 - x ^ d + x * u := by
  have hm : x ^ (1 - d) * x ^ d = x := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  unfold nextPeak heating cooling
  linear_combination u * hm

theorem fixed_iff {x : ℝ} (hx : x ∈ OpenUnit) (d u : ℝ) :
    nextPeak x d u = u ↔ u = kernel d x := by
  rw [nextPeak_eq hx.1, kernel_formula d hx.2.ne, eq_div_iff (sub_ne_zero.mpr hx.2.ne')]
  constructor <;> intro h <;> linarith

/-- The on-end is the maximum of both pieces of the periodic orbit. -/
theorem peak_dominates {x d s : ℝ} (hx : x ∈ OpenUnit) (hd : d ∈ OpenUnit) (hs : 0 ≤ s) :
    cooling x s (kernel d x) ≤ kernel d x ∧
    (s ≤ d → heating x s (cooling x (1 - d) (kernel d x)) ≤ kernel d x) := by
  have hk := kernel_bounds hd hx
  have hc (t : ℝ) (ht : 0 ≤ t) : cooling x t (kernel d x) ≤ kernel d x := by
    exact mul_le_of_le_one_right hk.1.le (Real.rpow_le_one hx.1.le hx.2.le ht)
  refine ⟨hc s hs, fun hsd => ?_⟩
  have hb : cooling x (1 - d) (kernel d x) ∈ UnitSeg :=
    ⟨mul_nonneg hk.1.le (Real.rpow_nonneg hx.1.le _),
      (hc _ (sub_nonneg.mpr hd.2.le)).trans hk.2.le⟩
  exact (segment_order hx hb hsd).1.trans_eq ((fixed_iff hx d _).mpr rfl)

def coldPeak (x d : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => nextPeak x d (coldPeak x d n)

theorem coldPeak_closed {x : ℝ} (hx : x ∈ OpenUnit) (d : ℝ) (n : ℕ) :
    coldPeak x d n = (1 - x ^ n) * kernel d x := by
  induction n with
  | zero => simp [coldPeak]
  | succ n ih =>
    have h := (fixed_iff hx d (kernel d x)).mpr rfl
    rw [nextPeak_eq hx.1] at h
    rw [coldPeak, nextPeak_eq hx.1, ih, pow_succ]
    linarith

theorem coldPeak_tendsto {x : ℝ} (hx : x ∈ OpenUnit) (d : ℝ) :
    Tendsto (coldPeak x d) atTop (𝓝 (kernel d x)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2)).mul_const (kernel d x)
  simpa only [funext (coldPeak_closed hx d), sub_zero, one_mul] using h

/-- A finite positive spectrum, allowing zero weights and the compactifying
endpoints. Finite physical time constants are distinguished by `Physical`. -/
structure Law where
  n : ℕ
  x : Fin n → ℝ
  w : Fin n → ℝ
  support : ∀ i, x i ∈ UnitSeg
  positive : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

namespace Law
def Physical (μ : Law) := ∀ i, μ.x i ∈ OpenUnit
def avg (μ : Law) (f : ℝ → ℝ) := ∑ i, μ.w i * f (μ.x i)
def moment (μ : Law) (p : ℝ) := μ.avg (fun x => x ^ p)
def step (μ : Law) (p : ℝ) := μ.avg (fun x => 1 - x ^ p)
def peak (μ : Law) (d : ℝ) := μ.avg (kernel d)
def mean (μ : Law) := μ.avg id

theorem step_eq (μ : Law) (p : ℝ) : μ.step p = 1 - μ.moment p := by
  simp only [step, moment, avg, mul_sub, mul_one, Finset.sum_sub_distrib, μ.mass]

@[simp] theorem moment_one (μ : Law) : μ.moment 1 = μ.mean := by simp [moment, mean, avg]
@[simp] theorem step_one (μ : Law) : μ.step 1 = 1 - μ.mean := by rw [step_eq, moment_one]

theorem avg_mono (μ : Law) {f g : ℝ → ℝ} (h : ∀ x ∈ UnitSeg, f x ≤ g x) :
    μ.avg f ≤ μ.avg g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (μ.support i)) (μ.positive i)

theorem avg_const (μ : Law) (c : ℝ) : μ.avg (fun _ => c) = c := by
  simp [avg, ← Finset.sum_mul, μ.mass]

theorem avg_sub (μ : Law) (f g : ℝ → ℝ) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_add (μ : Law) (f g : ℝ → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_scale (μ : Law) (c : ℝ) (f : ℝ → ℝ) :
    μ.avg (fun x => c * f x) = c * μ.avg f := by
  simp only [avg, Finset.mul_sum, mul_left_comm c]

/-- A two-mode model, with weight w on the second node. -/
def pair {a b w : ℝ} (ha : a ∈ UnitSeg) (hb : b ∈ UnitSeg) (hw : w ∈ UnitSeg) : Law where
  n := 2
  x i := if i = 0 then a else b
  w i := if i = 0 then 1 - w else w
  support i := by split <;> assumption
  positive i := by split; exact sub_nonneg.mpr hw.2; exact hw.1
  mass := by simp [Fin.sum_univ_two]

theorem pair_avg {a b w : ℝ} (ha : a ∈ UnitSeg) (hb : b ∈ UnitSeg) (hw : w ∈ UnitSeg)
    (f : ℝ → ℝ) :
    (pair ha hb hw).avg f = (1 - w) * f a + w * f b := by
  simp [avg, pair, Fin.sum_univ_two]

end Law
end PulseThermal
