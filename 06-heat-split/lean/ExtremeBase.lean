import OutletAllocation

/-! The reference cold outlet r is in (0,1). We distinguish the dimensionless
contact flow, the supporting line's slope, and the gain relative to initial duty. -/
noncomputable section
namespace Outlet.Extreme

def logRise (r : ℝ) : ℝ := -Real.log (1-r)
def theta (r : ℝ) : ℝ := logRise r / r
def marginal (r : ℝ) : ℝ := 1 - theta r * Real.exp (1-theta r)
def bound (r : ℝ) : ℝ := (1-r)/r * marginal r
def contact (r : ℝ) : ℝ := logRise r / (theta r - 1)
def receiver (r : ℝ) : ℝ := (1-r) * (theta r - 1) / r
def hotLimit (r u : ℝ) : ℝ := u * (1 - Real.exp (-logRise r / u))

end Outlet.Extreme
