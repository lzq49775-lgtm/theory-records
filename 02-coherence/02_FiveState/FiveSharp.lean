import FivePolygon
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Conditional on the usual first-harmonic formulas for a homogeneous ring with
clockwise rate 1+h and counterclockwise rate 1. -/
noncomputable section
namespace Five
open Real Filter Topology
set_option maxHeartbeats 1000000

def phi := 2 * (π/5)
def decay (h : ℝ) := (2+h)*(1-cos phi)
def freq (h : ℝ) := h*sin phi
def entropy (h : ℝ) := h * Real.log (1+h)
def pseudo (h : ℝ) := 2*h^2/(2+h)

private theorem phase : 1 + cos phi = 10*k0 := by
  unfold phi k0
  rw [cos_two_mul,cos_pi_div_five]
  linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private theorem w2 (h : ℝ) : (1/5)*freq h^2 = 2*k0*h^2*(1-cos phi) := by
  have he : sin phi ^ 2 = (10*k0)*(1-cos phi) := by
    rw [← phase]
    linarith only [sin_sq_add_cos_sq phi]
  unfold freq
  rw [mul_pow,he]
  ring

theorem ring_pseudo {h : ℝ} (hh : 0 < h) :
    (1/5)*freq h^2 = k0 * decay h * pseudo h := by
  rw [w2]
  unfold decay pseudo
  have hz : 0 < 2+h := by linarith
  field_simp
  ring

theorem ring_real {h : ℝ} (hh : 0 < h) :
    ((1/5)*freq h^2)/(decay h * entropy h) =
      2*k0 / ((2+h)*(h⁻¹ * Real.log (1+h))) := by
  have hphi : 0 < 1-cos phi := by linarith [phase,constants.hc.2]
  have hlog := Real.log_pos (show 1 < 1+h by linarith)
  rw [w2]
  unfold decay entropy
  field_simp
  ring

theorem ring_limit :
    Tendsto (fun h => ((1/5)*freq h^2)/(decay h * entropy h)) (𝓝[>] (0 : ℝ)) (𝓝 k0) := by
  have hd : Tendsto (fun h : ℝ => h⁻¹ * Real.log (1+h)) (𝓝[>] 0) (𝓝 1) := by
    simpa [smul_eq_mul] using (Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto_slope_zero_right
  have hi : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h2 : Tendsto (fun h : ℝ => 2+h) (𝓝[>] 0) (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hi
  have ht := (tendsto_const_nhds (x := 2*k0)).div (h2.mul hd) (by norm_num)
  have hlim : Tendsto (fun h : ℝ => 2*k0 / ((2+h)*(h⁻¹ * Real.log (1+h))))
      (𝓝[>] 0) (𝓝 k0) := by simpa using ht
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (ring_real hh).symm

#check polygon
#check ring_limit
#print axioms moment
#print axioms scalar
#print axioms unscale
#print axioms length_bound
#print axioms closed_chain
#print axioms polygon
#print axioms ring_pseudo
#print axioms ring_limit
end Five
