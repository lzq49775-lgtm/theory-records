import PulseThermal.Dyadic
import PulseThermal.Localization

/-! Integer grid enclosures of a decay, a fractional decay, and the
thermal kernel. A numerator i represents i / (3 · 10^80). -/

noncomputable section
open Set
namespace PulseThermal.Grid
open Dyadic

def S : ℕ := 3*10^80
def v (a : ℕ) := val a S
def point (s : ℕ) := Real.exp (-v s)

theorem Spos : 0 < S := by norm_num [S]
theorem Sr : (0:ℝ) < S := by exact_mod_cast Spos
theorem mono {a b : ℕ} : v a ≤ v b ↔ a ≤ b := val_le Spos
theorem strict {a b : ℕ} : v a < v b ↔ a < b := lt_iff_lt_of_le_iff_le mono
theorem pos {a : ℕ} (h : 0 < a) : 0 < v a :=
  div_pos (by exact_mod_cast h : (0:ℝ) < a) Sr
theorem nn (a : ℕ) : 0 ≤ v a := val_nonneg _ _
theorem base : v S = 1 := div_self Sr.ne'
theorem add (a b : ℕ) : v (a+b) = v a + v b := by simp [v,val,add_div]
theorem sub {a b : ℕ} (h : b ≤ a) : v (a-b) = v a - v b := by
  simp [v,val,Nat.cast_sub h,sub_div]
theorem unit {a : ℕ} (h0 : 0 < a) (h1 : a < S) : v a ∈ OpenUnit :=
  ⟨pos h0,(strict.mpr h1).trans_eq base⟩

theorem point_mem {s : ℕ} (hs : 0 < s) : point s ∈ OpenUnit :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (pos hs))⟩
theorem point_anti {s t : ℕ} (h : s < t) : point t < point s :=
  Real.exp_lt_exp.mpr (neg_lt_neg (strict.mpr h))

/-- Round a nonnegative rational to the common scale. -/
def fd (a b : ℕ) := a*S/b
def fu (a b : ℕ) := a*S/b+1

theorem fd_le (a : ℕ) {b : ℕ} (hb : 0 < b) : v (fd a b) ≤ val a b := by
  have h := div_le_div_of_nonneg_right (down (a := a*S) hb) Sr.le
  unfold val at h
  rw [Nat.cast_mul,mul_div_right_comm,mul_div_cancel_right₀ _ Sr.ne'] at h
  exact h

theorem le_fu (a : ℕ) {b : ℕ} (hb : 0 < b) : val a b ≤ v (fu a b) := by
  have h := div_le_div_of_nonneg_right (up (a := a*S) hb) Sr.le
  unfold val at h
  rw [Nat.cast_mul,mul_div_right_comm,mul_div_cancel_right₀ _ Sr.ne'] at h
  exact h

def lo (a : ℕ) := fd (below a (S*S)) den
def hi (a : ℕ) := fu (above a (S*S)) den

theorem exponential_grid (s p : ℕ) :
    point s ^ v p ∈ Icc (v (lo (s*p))) (v (hi (s*p))) := by
  have h := exponential (s*p) (Nat.mul_pos Spos Spos)
  have he : point s ^ v p = Real.exp (-(val (s*p) (S*S))) := by
    rw [point,← Real.exp_mul,v,v,val,val,val,Nat.cast_mul,Nat.cast_mul,neg_mul,div_mul_div_comm]
  rw [he]
  exact ⟨(fd_le _ posDen).trans h.1,h.2.trans (le_fu _ posDen)⟩

theorem decay_grid (s : ℕ) :
    point s ∈ Icc (v (lo (s*S))) (v (hi (s*S))) := by
  simpa only [base,Real.rpow_one] using exponential_grid s S

def kLo (d s : ℕ) := fd (S-hi (s*d)) (S-lo (s*S))
def kHi (d s : ℕ) := fu (S-lo (s*d)) (S-hi (s*S))
def regular (d s : ℕ) : Prop := 0 < s ∧ hi (s*S) < S ∧ hi (s*d) ≤ S
instance (d s : ℕ) : Decidable (regular d s) := by unfold regular; infer_instance

theorem quot {a b : ℕ} (ha : a ≤ S) (hb : b < S) :
    val (S-a) (S-b) = (1-v a)/(1-v b) := by
  rw [← base,← sub ha,← sub hb.le]
  unfold v val
  exact (div_div_div_cancel_right₀ Sr.ne' _ _).symm

theorem kernel_grid {s d : ℕ} (h : regular d s) :
    kernel (v d) (point s) ∈ Icc (v (kLo d s)) (v (kHi d s)) := by
  have hx := point_mem h.1
  have h1 := decay_grid s
  have h2 := exponential_grid s d
  have hs := (mono.mp (h1.1.trans h1.2)).trans_lt h.2.1
  have hd := (mono.mp (h2.1.trans h2.2)).trans h.2.2
  have ht := (strict.mpr h.2.1).trans_eq base
  have hw := (mono.mpr h.2.2).trans_eq base
  have hl := fd_le (S-hi (s*d)) (Nat.sub_pos_of_lt hs)
  have hu := le_fu (S-lo (s*d)) (Nat.sub_pos_of_lt h.2.1)
  rw [quot h.2.2 hs] at hl
  rw [quot hd h.2.1] at hu
  rw [kernel_formula _ hx.2.ne]
  exact ⟨hl.trans (div_le_div₀ (sub_nonneg.mpr (h2.2.trans hw)) (sub_le_sub_left h2.2 _)
    (sub_pos.mpr hx.2) (sub_le_sub_left h1.1 _)),
    (div_le_div₀ (sub_nonneg.mpr (h2.1.trans (h2.2.trans hw))) (sub_le_sub_left h2.1 _)
      (sub_pos.mpr ht) (sub_le_sub_left h1.2 _)).trans hu⟩

end PulseThermal.Grid
