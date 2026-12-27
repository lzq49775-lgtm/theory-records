import PulseThermal.RateDrive

/-! An explicit signed quartic on the five contact boxes. Four weighted
derivatives have a uniform one-sided bound independent of the sample gap. -/

noncomputable section
open Set
namespace PulseThermal.Free

def barrier (z : ℝ) := (z-1/4)*(z-1)*(z-4)*(z-10)
def d1 (z : ℝ) := 4*z^3-45.75*z^2+115.5*z-53.5
def d2 (z : ℝ) := 12*z^2-91.5*z+115.5
def d3 (z : ℝ) := 24*z-91.5
def b2 (p z : ℝ) := d2 z+p*d1 z
def b3 (p z : ℝ) := d3 z+2*p*d2 z+p^2*d1 z
def b4 (p q z : ℝ) := 24+(2*p+q)*d3 z+(p^2+2*p*q)*d2 z+p^2*q*d1 z

variable {p q z : ℝ}

theorem quartic_one : Drift 0 barrier d1 := by
  intro x
  have h := hasDerivAt_id' x
  convert (((h.sub_const (1/4)).mul (h.sub_const 1)).mul (h.sub_const 4)).mul
    (h.sub_const 10) using 1
  unfold d1
  ring

theorem d1_slope (z : ℝ) : HasDerivAt d1 (d2 z) z := by
  have h := hasDerivAt_id' z
  convert ((((h.pow 3).const_mul 4).sub ((h.pow 2).const_mul 45.75)).add
    (h.const_mul 115.5)).sub_const 53.5 using 1
  unfold d2
  norm_num
  ring

theorem d2_slope (z : ℝ) : HasDerivAt d2 (d3 z) z := by
  have h := hasDerivAt_id' z
  convert (((h.pow 2).const_mul 12).sub (h.const_mul 91.5)).add_const 115.5 using 1
  unfold d3
  norm_num
  ring

theorem quartic_two : Drift p d1 (b2 p) := by
  intro x
  simpa only [b2,add_sub_cancel_right] using d1_slope x

theorem quartic_three : Drift p (b2 p) (b3 p) := by
  intro x
  convert (d2_slope x).add ((d1_slope x).const_mul p) using 1
  unfold b2 b3
  ring

theorem quartic_four : Drift q (b3 p) (b4 p q) := by
  intro x
  have h : HasDerivAt d3 24 x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 24).sub_const 91.5
  convert (h.add ((d2_slope x).const_mul (2*p))).add ((d1_slope x).const_mul (p^2)) using 1
  unfold b3 b4
  ring

theorem quartic_cap (hz : z ∈ Icc (0:ℝ) 21) (hp : p ∈ UnitSeg) (hq : q ∈ Icc (0:ℝ) 4) :
    b4 p q z ≤ 1000000 := by
  have z0 := hz.1
  have zp := hz.2
  have z2 := pow_le_pow_left₀ z0 zp 2
  have z3 := pow_le_pow_left₀ z0 zp 3
  have h1 : d1 z ≤ 42000 := by unfold d1; linarith only [zp,z3,sq_nonneg z]
  have h2 : d2 z ≤ 5500 := by unfold d2; linarith only [z0,z2]
  have h3 : d3 z ≤ 504 := by unfold d3; linarith only [zp]
  have h0 := hp.1
  have q0 := hq.1
  have hs : p^2 ≤ 1 := pow_le_one₀ h0 hp.2
  have ha : 2*p+q ≤ 6 := by linarith only [hp.2,hq.2]
  have hb : p^2+2*p*q ≤ 9 := by
    linarith only [hs,mul_le_mul hp.2 hq.2 q0 zero_le_one]
  have hc : p^2*q ≤ 4 := by simpa using mul_le_mul hs hq.2 q0 zero_le_one
  unfold b4
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ p^2*q by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ p^2+2*p*q by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*p+q by positivity),ha,hb,hc]

theorem barrier_first (h : z ∈ Icc (0.5:ℝ) 0.6) : barrier z ≤ -1 := by
  have h₁ : 0.25 ≤ z-1/4 := by linarith only [h.1]
  have h₂ : 0.4 ≤ 1-z := by linarith only [h.2]
  have h₃ : 3 ≤ 4-z := by linarith only [h.2]
  have h₄ : 9 ≤ 10-z := by linarith only [h.2]
  have he : 0.25*0.4*3*9 ≤ (z-1/4)*(1-z)*(4-z)*(10-z) := by gcongr
  unfold barrier
  linarith only [he]

theorem barrier_second (h : z ∈ Icc (2:ℝ) 3) : 1 ≤ barrier z := by
  have h₁ : 1 ≤ z-1/4 := by linarith only [h.1]
  have h₂ : 1 ≤ z-1 := by linarith only [h.1]
  have h₃ : 1 ≤ 4-z := by linarith only [h.2]
  have h₄ : 7 ≤ 10-z := by linarith only [h.2]
  have he : 1*1*1*7 ≤ (z-1/4)*(z-1)*(4-z)*(10-z) := by gcongr
  unfold barrier
  linarith only [he]

theorem barrier_third (h : z ∈ Icc (5:ℝ) 6) : barrier z ≤ -1 := by
  have h₁ : 4 ≤ z-1/4 := by linarith only [h.1]
  have h₂ : 4 ≤ z-1 := by linarith only [h.1]
  have h₃ : 1 ≤ z-4 := by linarith only [h.1]
  have h₄ : 4 ≤ 10-z := by linarith only [h.2]
  have he : 4*4*1*4 ≤ (z-1/4)*(z-1)*(z-4)*(10-z) := by gcongr
  unfold barrier
  linarith only [he]

theorem barrier_last (h : z ∈ Icc (20:ℝ) 21) : 1 ≤ barrier z := by
  have h₁ : 1 ≤ z-1/4 := by linarith only [h.1]
  have h₂ : 1 ≤ z-1 := by linarith only [h.1]
  have h₃ : 1 ≤ z-4 := by linarith only [h.1]
  have h₄ : 1 ≤ z-10 := by linarith only [h.1]
  have he : 1*1*1*1 ≤ (z-1/4)*(z-1)*(z-4)*(z-10) := by gcongr
  unfold barrier
  linarith only [he]

end PulseThermal.Free
