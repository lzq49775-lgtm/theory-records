import WideSmall
import WideLong

/-! A pure chain is exactly optimal over all finite graphs for every
positive budget. All assumptions on the (possibly smooth) primitives are
listed in Alternating. -/
namespace Diode.Bands.Alternating
noncomputable section
open Wide

theorem witness (t : Alternating) (p : ℕ) (hp : 0 < p) :
    Sized t.d.K false (used t.n p) 0 t.d.L t.d.L 0 (t.rate p) 1 := by
  rw [used]
  split
  next le => exact t.small_chain hp le
  next gt => exact t.long_chain (not_le.mp gt)

/-- The closed form, attainable ratio and unrestricted network cap are
certified in the same pair of laws. All operations inside the casts
are natural-number operations, including truncated subtraction. -/
theorem all_budgets (t : Alternating) (p : ℕ) (hp : 0 < p) :
    let j := min (p/2) t.n
    let s := (t.n+1-p)/2
    let T := 1+t.D*(j:ℝ)/(t.A+t.n*t.l+t.D*(s:ℝ))
    used t.n p ≤ p ∧
    Sized t.d.K false (used t.n p) 0 t.d.L t.d.L 0 T 1 ∧
    t.d.Built (used t.n p) T 1 ∧ ratio T 1=T ∧
    ∀ (q : ℕ) (f r : ℝ), q ≤ p → t.d.Built q f r → ratio f r ≤ T := by
  have W := t.witness p hp
  refine ⟨(spend t.n p).1,W,W.integrated,?_,fun _ _ _ q s => t.graph_cap s q⟩
  change ratio (t.rate p) 1=t.rate p
  rw [ratio,max_eq_left (t.rate_one p),min_eq_right (t.rate_one p),div_one]

end
end Diode.Bands.Alternating

