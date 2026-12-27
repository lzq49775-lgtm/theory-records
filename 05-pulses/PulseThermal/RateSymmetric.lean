import PulseThermal.RateTaylor
import PulseThermal.RateBoxes
import PulseThermal.RateAffine

/-! Central difference using two positive, distinct times.
For error e=t³ choose times p±t/2. -/
noncomputable section
open Set
namespace PulseThermal.Free

def leftCoeff (B C h : ℝ) := -(B/2 + C/(2*h))
def rightCoeff (B C h : ℝ) := -B/2 + C/(2*h)

variable {A B C p E l t r s z h w : ℝ}

theorem central_identity (hh : 0 < h) :
    limitPlane A B C p z -
      trial (p-h) (p+h) A (leftCoeff B C h) (rightCoeff B C h) z =
    B/2*Real.exp (-p*z)*evenDiff (h*z)+C/(2*h)*Real.exp (-p*z)*oddDiff (h*z) := by
  have h1 : Real.exp (-(p-h)*z) = Real.exp (-p*z)*Real.exp (h*z) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(p+h)*z) = Real.exp (-p*z)*Real.exp (-(h*z)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold limitPlane trial leftCoeff rightCoeff evenDiff oddDiff
  rw [h1,h2]
  field_simp
  ring

theorem Located.central_error (m : Located A B C p E l t r s)
    (hh : h ∈ Ioc (0:ℝ) 0.05) (hz : 0 ≤ z) :
    |limitPlane A B C p z -
      trial (p-h) (p+h) A (leftCoeff B C h) (rightCoeff B C h) z| ≤ 0.9*h^2 := by
  have h0 := hh.1
  have hb := m.hB.1
  have hc := m.hC
  have hg := mul_nonneg h0.le hz
  obtain ⟨e1,e2⟩ := even_est hg
  obtain ⟨o1,o2⟩ := odd_est hg
  rw [central_identity h0,abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) e1)
      (mul_nonneg (by positivity) o1))]
  have he : Real.exp (-(p-h)*z) = Real.exp (-p*z) * Real.exp (h*z) := by
    rw [← Real.exp_add]; congr 1; ring
  have hp : 0.52 ≤ p-h := by linarith only [m.window.1,hh.2]
  obtain ⟨g2,g3⟩ := damped hp hz
  calc
    _ ≤ B/2*Real.exp (-p*z)*((h*z)^2*Real.exp (h*z))+
        C/(2*h)*Real.exp (-p*z)*((h*z)^3*Real.exp (h*z)/3) :=
      add_le_add (mul_le_mul_of_nonneg_left e2 (by positivity))
        (mul_le_mul_of_nonneg_left o2 (by positivity))
    _ = h^2 * (B/2*(z^2*Real.exp (-(p-h)*z))+C/6*(z^3*Real.exp (-(p-h)*z))) := by
      rw [he]
      field_simp
      ring
    _ ≤ h^2 * (0.5/2*2.2+0.18/6*11) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
      exact add_le_add
        (mul_le_mul (div_le_div_of_nonneg_right m.hB.2 (by norm_num)) g2
          (by positivity) (by norm_num))
        (mul_le_mul (div_le_div_of_nonneg_right m.smallC (by norm_num)) g3
          (by positivity) (by norm_num))
    _ ≤ _ := by linarith only [sq_nonneg h]

theorem Located.implemented (m : Located A B C p E l t r s)
    (hh : h ∈ Ioc (0:ℝ) 0.05) :
    ∀ x ∈ UnitSeg, |kernel (1/2) x-plane (p-h) (p+h) A (leftCoeff B C h) (rightCoeff B C h) x|
      ≤ E+0.9*h^2 := by
  have hp : 0 < p-h := by linarith only [m.window.1,hh.2]
  apply plane_from_z hp (add_pos m.hp hh.1)
  · exact m.tail.le.trans (le_add_of_nonneg_right (by positivity))
  intro z hz
  exact (abs_sub_le _ (limitPlane A B C p z) _).trans
    (add_le_add (m.toRipple.uniform hz) (m.central_error hh hz))

theorem Located.gain (m : Located A B C p E l t r s)
    (hw : w ∈ Ioc (0:ℝ) 0.1) :
    cost (leftCoeff B C (w/2)) (rightCoeff B C (w/2)) (w^3) ≤ 0.36*w^2 := by
  have h0 := hw.1
  have hb := m.hB.1
  have hc := m.hC
  have h1 : B*w ≤ 0.36 := by linarith only [mul_le_mul m.hB.2 hw.2 h0.le (by norm_num)]
  have hu : |leftCoeff B C (w/2)|+|rightCoeff B C (w/2)| ≤ 0.36/w := by
    unfold leftCoeff rightCoeff
    rw [show 2*(w/2) = w by ring,abs_neg,abs_of_nonneg (show 0 ≤ B/2+C/w by positivity)]
    by_cases hg : 0 ≤ -B/2+C/w
    · rw [abs_of_nonneg hg,show B/2+C/w+(-B/2+C/w) = 2*C/w by ring]
      exact div_le_div_of_nonneg_right (by linarith only [m.smallC]) h0.le
    rw [abs_of_neg (not_le.mp hg),show B/2+C/w+ -(-B/2+C/w) = B by ring]
    exact (le_div_iff₀ h0).mpr h1
  unfold cost
  apply (mul_le_mul_of_nonneg_right hu (pow_nonneg h0.le 3)).trans
  field_simp
  rw [div_le_iff₀ h0]
  exact le_of_eq (by ring)

theorem Located.two_times (m : Located A B C p E l t r s)
    (hw : w ∈ Ioc (0:ℝ) 0.1) :
    1/2 < p-w/2 ∧ p-w/2 < p+w/2 ∧ p+w/2 < 1 ∧
    noisy (1/2) (p-w/2) (p+w/2) (w^3) (E+0.6*w^2) := by
  have h1 : 1/2 < p-w/2 := by linarith only [m.window.1,hw.2]
  have h2 : p-w/2 < p+w/2 := by linarith only [hw.1]
  have h3 : p+w/2 < 1 := by linarith only [m.window.2,hw.2]
  have hp := (show (0:ℝ) < 1/2 by norm_num).trans h1
  refine ⟨h1,h2,h3,(noisy_affine Half.unit.1 hp (hp.trans h2) (pow_nonneg hw.1.le _)).mpr
    ⟨A,leftCoeff B C (w/2),rightCoeff B C (w/2),?_⟩⟩
  intro x hx
  have hh : w/2 ∈ Ioc (0:ℝ) 0.05 :=
    ⟨half_pos hw.1,by linarith only [hw.2]⟩
  exact (m.implemented hh x hx).trans (by linarith only [m.gain hw,sq_nonneg w])

end PulseThermal.Free
