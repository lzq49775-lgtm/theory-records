import PulseThermal.Printed
import PulseThermal.Comparison

/-! Deterministic instrument allowances. The nominal law is evaluated at
the actual period. Only fixed offsets are covered, not cycle-to-cycle jitter. -/

noncomputable section
open Set
namespace PulseThermal
open ClockError

variable {a b c d p u : ℝ}

theorem gain_error {a x y s : ℝ} (ha : 0 ≤ a) (h : |x-y| ≤ s) :
    |a*x-a*y| ≤ a*s := by
  rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left h ha

theorem AffineBound.shifted (h : AffineBound d p a b c u) {μ : Law} (hμ : μ.Physical)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) (hp : 0 < p)
    {D P Q : ℝ} (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q) :
    |μ.peak D - (a+b*μ.step P-c*μ.step Q)| ≤
      u + dutyCost D d + b*stepCost P p + c*stepCost Q 1 := by
  have h0 := abs_le.mp (h μ)
  have h1 := abs_le.mp (peak_diff hμ hD hd)
  have h2 := abs_le.mp (gain_error hb (step_diff μ hP hp))
  have h3 := abs_le.mp (gain_error hc (step_diff μ hQ zero_lt_one))
  rw [abs_le]
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

theorem AffineBound.readout (h : AffineBound d p a b c u) {μ : Law} (hμ : μ.Physical)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) (hp : 0 < p)
    {D P Q : ℝ} (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q)
    {R R' X' Y' eR eX eY : ℝ} (hr : 0 ≤ R)
    (dr : |R-R'| ≤ eR) (dx : |R*μ.step P-X'| ≤ eX) (dy : |R*μ.step Q-Y'| ≤ eY) :
    |R*μ.peak D - (a*R'+b*X'-c*Y')| ≤
      (u+dutyCost D d+b*stepCost P p+c*stepCost Q 1)*(R'+eR) + a*eR+b*eX+c*eY := by
  let V := u+dutyCost D d+b*stepCost P p+c*stepCost Q 1
  have hs := h.shifted hμ hb hc hd hp hD hP hQ
  have hv : 0 ≤ V := (abs_nonneg _).trans hs
  have hw : V*R ≤ V*(R'+eR) := mul_le_mul_of_nonneg_left
    (by linarith only [(abs_le.mp dr).2]) hv
  have h0 := abs_le.mp (gain_error hr hs)
  have h1 := abs_le.mp (gain_error ha dr)
  have h2 := abs_le.mp (gain_error hb dx)
  have h3 := abs_le.mp (gain_error hc dy)
  unfold V at hw
  rw [abs_le]
  constructor <;> linarith only [hw,h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

theorem AffineBound.implemented {α β γ : ℝ} (h : AffineBound d p a b c u) {μ : Law}
    (hμ : μ.Physical) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d) (hp : 0 < p)
    {D P Q : ℝ} (hD : 0 < D) (hP : 0 < P) (hQ : 0 < Q)
    {R R' X' Y' eR eX eY : ℝ} (hr : 0 ≤ R)
    (dr : |R-R'| ≤ eR) (dx : |R*μ.step P-X'| ≤ eX) (dy : |R*μ.step Q-Y'| ≤ eY)
    (hon : 0 ≤ α) (he : |α-β| ≤ γ) :
    |α*(R*μ.peak D) - β*(a*R'+b*X'-c*Y')| ≤
      α*((u+dutyCost D d+b*stepCost P p+c*stepCost Q 1)*(R'+eR) + a*eR+b*eX+c*eY)
        + γ*|a*R'+b*X'-c*Y'| := by
  have h0 := gain_error hon (h.readout hμ ha hb hc hd hp hD hP hQ hr dr dx dy)
  refine (abs_sub_le _ (α*(a*R'+b*X'-c*Y')) _).trans (add_le_add h0 ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

theorem Sampling.simple_bound : AffineBound (1/2) (3/7) 0.502710344 0.697587551
    0.197583837 0.00271406 := by
  intro μ
  simpa only [Sampling.estimate,Sampling.E,Sampling.p,mul_one,one_mul] using
    Sampling.engineering μ (show (0:ℝ) ≤ 1 by norm_num) rfl rfl rfl

end PulseThermal
