import Swing.DriftOptimal

/-! A closed-form noiseless price of linear drift for odd record lengths.
The largest attainable exterior argument follows from a plane identity.
Optimality then follows by comparison with the angle certified by the
general lower bound. -/
noncomputable section
open Set Polynomial Polynomial.Chebyshev
open scoped Real
namespace PulseThermal.Swing.Cycle.Drift

def argument (n : ℕ) (a : ℝ) := 2*right a + left n a
def orthogonal (n : ℕ) (a : ℝ) := 2*Real.sin a - Real.sin (gap n-a)
def best (n : ℕ) := Real.sqrt (5+4*Real.cos (gap n))
def oddGain (n : ℕ) := (T ℝ (n:ℤ)).eval (best n)

variable {n : ℕ} {a b : ℝ}

theorem identity (n : ℕ) (a : ℝ) :
    argument n a ^2 + orthogonal n a ^2 = 5+4*Real.cos (gap n) := by
  have h := Real.cos_add a (gap n-a)
  rw [show a+(gap n-a)=gap n by ring] at h
  unfold argument right left orthogonal
  linarith only [Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq (gap n-a),h]

theorem exists_angle (hn : 3 ≤ n) : ∃ a ∈ Ioo 0 (gap n), orthogonal n a = 0 := by
  have hp := Real.sin_pos_of_pos_of_lt_pi (gap_pos hn)
    (lt_of_le_of_lt (gap_le hn) (by linarith only [Real.pi_pos]))
  have hc : Continuous (orthogonal n) := by unfold orthogonal; fun_prop
  have h1 : orthogonal n 0 < 0 := by
    rw [orthogonal,Real.sin_zero,sub_zero]
    linarith only [hp]
  have h2 : 0 < orthogonal n (gap n) := by
    rw [orthogonal,sub_self,Real.sin_zero]
    linarith only [hp]
  exact intermediate_value_Ioo (gap_pos hn).le hc.continuousOn ⟨h1,h2⟩

theorem argument_gt (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) : 1 < argument n a := by
  have ht : a ∈ Icc 0 (gap n) := ⟨ha.1.le,ha.2.le⟩
  have h1 := width_ok hn ht
  have h2 : 1/2 ≤ right a := half_cos hn ht
  unfold argument
  unfold width at h1
  linarith only [h1,h2]

theorem argument_max (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) (he : orthogonal n a = 0) :
    argument n a = best n := by
  rw [best,← identity n a,he,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
    Real.sqrt_sq (zero_le_one.trans (argument_gt hn ha).le)]

theorem positive_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) : H n s ≤ H n t := by
  rw [Cycle.expansion n s,Cycle.expansion n t]
  exact add_le_add_right (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst _) (Cycle.weight_nonneg i)) _

theorem curve_arg (n : ℕ) (a : ℝ) :
    (curve n a).eval 1 = H n ((argument n a-1)/2) := by
  rw [curve_H,argument,width]
  congr 1
  ring

theorem curve_max (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) (he : orthogonal n a = 0)
    (hb : b ∈ Ioo 0 (gap n)) : (curve n b).eval 1 ≤ (curve n a).eval 1 := by
  have h : argument n b ≤ argument n a := by
    have ht := identity n a
    rw [he] at ht
    nlinarith only [identity n b,ht,sq_nonneg (orthogonal n b),argument_gt hn ha,argument_gt hn hb]
  rw [curve_arg,curve_arg]
  exact positive_mono (div_nonneg (sub_nonneg.mpr (argument_gt hn hb).le) (by norm_num))
    (by linarith only [h]) _

theorem closed (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioo 0 (gap n)) (he : orthogonal n a = 0) :
    solves n 0 0 (1/oddGain n) (fun x => sumUp (curve n a) x / oddGain n) := by
  have h : (curve n a).eval 1 = oddGain n := by
    rw [curve_arg,H_eq,argument_max hn ha he,
      show 1+2*((best n-1)/2) = best n by ring,oddGain]
  rw [← h]
  constructor
  · have hu := upper (odd_ok hn ho ha) (d:=0) (l:=0) le_rfl zero_lt_one (Or.inr rfl)
    unfold rule at hu
    simpa only [radius,margin,mul_zero,zero_mul,mul_one,one_mul,add_zero] using hu
  · intro r E hs
    obtain ⟨b,hb,hb0⟩ := exists_root hn ho (d:=0) le_rfl zero_lt_one
    apply le_trans _ ((odd_exact hn ho hb hb0).2 r E hs)
    exact one_div_le_one_div_of_le (zero_lt_one.trans (odd_ok hn ho hb).large) (curve_max hn ha he hb)

end PulseThermal.Swing.Cycle.Drift
