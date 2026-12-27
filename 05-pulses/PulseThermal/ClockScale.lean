import PulseThermal.PulseChord

/-! Common scale for tick positions in an exponential coordinate,
adversarial readout budgets, and fixed-point coefficients. -/
noncomputable section
namespace PulseThermal.Clock

def S : ℕ := 1000000000000000000
def val (a : ℕ) : ℝ := (a:ℝ)/S

theorem pos : (0:ℝ) < S := by norm_num [S]
theorem val_mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) pos.le
theorem vn (a : ℕ) : 0 ≤ val a := div_nonneg (Nat.cast_nonneg _) pos.le
theorem v0 : val 0 = 0 := by simp [val]
theorem v1 : val S = 1 := div_self pos.ne'

end PulseThermal.Clock
