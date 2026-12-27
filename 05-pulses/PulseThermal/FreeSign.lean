import PulseThermal.FreeAffine
import PulseThermal.Half

/-! Five rational checks force the sign of the slow exponential in any
sufficiently accurate two-time affine estimate of the half-duty peak. -/

noncomputable section
namespace PulseThermal.Free

def dataKernel (z : ℝ) := 1/(1+Real.exp (-z/2))
def trial (u v a b c z : ℝ) := a+b*Real.exp (-u*z)+c*Real.exp (-v*z)

theorem in_z {u v a b c r : ℝ}
    (h : ∀ x ∈ UnitSeg, |kernel (1/2) x - plane u v a b c x| ≤ r)
    (z : ℝ) (hz : 0 ≤ z) :
    |dataKernel z - trial u v a b c z| ≤ r := by
  have hx : Real.exp (-z) ∈ UnitSeg := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have h' := h _ hx
  rw [Half.eval hx, plane, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul] at h'
  rw [show -z*(1/2) = -z/2 by ring,show -z*u = -u*z by ring,show -z*v = -v*z by ring] at h'
  exact h'

theorem grid_sign {a b c U V r : ℝ} (hv : V ≤ U) (hr : r ≤ 0.0013)
    (ha : |1-a| ≤ r)
    (h0 : |1/2-(a+b+c)| ≤ r) (h1 : |3/4-(a+b*U+c*V)| ≤ r)
    (h2 : |9/10-(a+b*U^2+c*V^2)| ≤ r)
    (h3 : |27/28-(a+b*U^3+c*V^3)| ≤ r) : b < 0 := by
  let Y0 := -b-c
  let Y1 := -b*U-c*V
  let Y2 := -b*U^2-c*V^2
  let Y3 := -b*U^3-c*V^3
  let w : ℝ := 9/20
  have hy : 0 < Y0 := by
    unfold Y0
    linarith only [(abs_le.mp ha).2,(abs_le.mp h0).1,hr]
  have hd1 : 0 < Y1-w*Y0 := by
    unfold Y0 Y1 w
    linarith only [abs_le.mp ha,abs_le.mp h0,abs_le.mp h1,hr]
  have hd2 : Y2-2*w*Y1+w^2*Y0 < 0 := by
    unfold Y0 Y1 Y2 w
    linarith only [abs_le.mp ha,abs_le.mp h0,abs_le.mp h1,abs_le.mp h2,hr]
  have hd3 : 0 < Y3-3*w*Y2+3*w^2*Y1-w^3*Y0 := by
    unfold Y0 Y1 Y2 Y3 w
    linarith only [abs_le.mp ha,abs_le.mp h0,abs_le.mp h1,abs_le.mp h2,abs_le.mp h3,hr]
  by_contra! hb
  have hbu := mul_nonneg hb (sub_nonneg.mpr hv)
  have hvw : w < V := by
    by_contra! h
    have e := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hy.le
    simp only [Y0,Y1] at e hd1
    linarith only [hbu,hd1,e]
  have e := mul_neg_of_pos_of_neg (sub_pos.mpr hvw) hd2
  have f := mul_nonneg hbu (sq_nonneg (U-w))
  simp only [Y0,Y1,Y2,Y3] at e hd3
  linarith only [hd3,e,f]

theorem rational_power (u : ℝ) (n : ℕ) :
    ((1/9 : ℝ)^n)^u = ((1/9:ℝ)^u)^n := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/9),
    mul_comm (n:ℝ),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/9),Real.rpow_natCast]

theorem rational_second : (1/9:ℝ)^(1/2:ℝ) = 1/3 := by
  have h := Half.square (show (0:ℝ) ≤ 1/9 by norm_num)
  have p := Real.rpow_pos_of_pos (show (0:ℝ) < 1/9 by norm_num) (1/2:ℝ)
  nlinarith

theorem slow_negative {u v a b c r : ℝ} (hu : 0 < u) (hv : u < v) (hr : r ≤ 0.0013)
    (h : ∀ x ∈ UnitSeg, |kernel (1/2) x - plane u v a b c x| ≤ r) : b < 0 := by
  have h0 := h 0 ⟨le_rfl,zero_le_one⟩
  rw [kernel_zero (by norm_num : (0:ℝ) < 1/2),plane,Real.zero_rpow hu.ne',
      Real.zero_rpow (hu.trans hv).ne'] at h0
  simp only [mul_zero,add_zero] at h0
  have site (n : ℕ) :
      |1/(1+(1/3:ℝ)^n) - (a+b*((1/9:ℝ)^u)^n+c*((1/9:ℝ)^v)^n)| ≤ r := by
    have hx : (1/9:ℝ)^n ∈ UnitSeg := ⟨by positivity,
        pow_le_one₀ (by norm_num) (by norm_num)⟩
    have H := h _ hx
    rw [Half.eval hx,plane,rational_power,rational_power,rational_power,rational_second] at H
    exact H
  have hvu : (1/9:ℝ)^v ≤ (1/9:ℝ)^u :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hv.le
  apply grid_sign (c := c) hvu hr h0
  · simpa only [pow_zero,mul_one,show (1:ℝ)+1=2 by norm_num] using site 0
  · simpa only [pow_one,show (1:ℝ)/(1+1/3)=3/4 by norm_num] using site 1
  · simpa only [show (1:ℝ)/(1+(1/3)^2)=9/10 by norm_num] using site 2
  · simpa only [show (1:ℝ)/(1+(1/3)^3)=27/28 by norm_num] using site 3

end PulseThermal.Free
