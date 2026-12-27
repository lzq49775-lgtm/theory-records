import Swing.Recovery
import PulseThermal.ClockPoly

/-! Transfer a certificate for two integer polynomials to an entire
interval of physical time constants. A common zero at y=1 was removed;
the original polynomial identity is checked again over the reals. -/
noncomputable section
namespace PulseThermal.Swing
open Clock (S pos)
open Clock.Poly

def residual (i j : ℕ) (a b r y : ℝ) :=
  (a*tick i y - b*tick j y)*(1+y^10) - r*(1-y^10)

theorem sign_test (p q : Terms) (f : Obs)
    (hp : ∀ t ∈ p, t.1 ≤ 30) (hq : ∀ t ∈ q, t.1 ≤ 30)
    (hc : cover p q 0 S)
    (he : ∀ y : ℝ, (1-y)*(eval q y - eval p y) = (S:ℝ)^2*f y) :
    ∀ y ∈ OpenUnit, 0 ≤ f y := by
  intro y hy
  have h := Clock.Poly.interval hp hq hc (Set.Ioo_subset_Icc_self hy)
  have hv := mul_nonneg (sub_nonneg.mpr hy.2.le) (sub_nonneg.mpr h)
  rw [he] at hv
  exact nonneg_of_mul_nonneg_right hv (pow_pos pos _)

theorem from_tests {i j : ℕ} {e a b r : ℝ}
    (hl : ∀ y ∈ OpenUnit, 0 ≤ residual i j (a*(1-e)) (b*(1+e)) (1-r) y)
    (hu : ∀ y ∈ OpenUnit, 0 ≤ -residual i j (a*(1+e)) (b*(1-e)) (1+r) y) :
    band i j e a b r := by
  intro y hy
  have hp : 0 < 1+y^10 := by have := hy.1; positivity
  constructor
  · rw [wave,← mul_div_assoc,div_le_iff₀ hp]
    exact sub_nonneg.mp (hl y hy)
  · rw [wave,← mul_div_assoc,le_div_iff₀ hp]
    exact sub_nonpos.mp (neg_nonneg.mp (hu y hy))

end PulseThermal.Swing
