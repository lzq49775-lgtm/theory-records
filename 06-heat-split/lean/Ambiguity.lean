import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exact counterflow model at unequal terminal differences.
Cold inlet 0, hot inlet 9, h = inverse hot heat-capacity rate, k = UA.
Only local evaluations with nonzero z are used. The heat transfer formula
is taken as the model. The two hidden parameter pairs are held fixed
when differentiating with respect to the cold heat-capacity rate.
-/
noncomputable section
namespace Ambiguity
open Real

def ell : ℝ := log (4/3)
def z (h k w : ℝ) := k * (w⁻¹ - h)
def G (h k w : ℝ) := h + z h k w / (k * (1 - exp (-z h k w)))
def duty (h k w : ℝ) := 9 / G h k w
def plus := duty (1/3) (3*ell/2)
def minus := duty (3/2) (2*ell)

theorem ell_bounds : 0 < ell ∧ ell < 7/24 := by
  refine ⟨log_pos (by norm_num), ?_⟩
  have h := log_lt_log (show (0:ℝ) < 4/3 by norm_num)
    (show (4:ℝ)/3 < (391/384)^16 by norm_num)
  rw [log_pow] at h
  norm_num at h
  unfold ell
  linarith only [h, log_le_sub_one_of_pos (show (0:ℝ) < 391/384 by norm_num)]

private theorem plus_data :
    z (1/3) (3*ell/2) 1 = ell ∧ exp (-ell) = 3/4 ∧ G (1/3) (3*ell/2) 1 = 3 := by
  have hz : z (1/3) (3*ell/2) 1 = ell := by unfold z; norm_num; ring
  have he : exp (-ell) = 3/4 := by
    rw [exp_neg, ell, exp_log (by norm_num)]
    norm_num
  refine ⟨hz, he, ?_⟩
  rw [G, hz, he]
  field_simp [ell_bounds.1.ne']
  ring

private theorem minus_data :
    z (3/2) (2*ell) 1 = -ell ∧ exp (- -ell) = 4/3 ∧ G (3/2) (2*ell) 1 = 3 := by
  have hz : z (3/2) (2*ell) 1 = -ell := by unfold z; norm_num; ring
  have he : exp (- -ell) = 4/3 := by rw [neg_neg, ell, exp_log (by norm_num)]
  refine ⟨hz, he, ?_⟩
  rw [G, hz, he]
  field_simp [ell_bounds.1.ne']
  ring

/-- At w=1 each cold outlet equals the duty. Only the unmeasured hot
outlets differ. The common terminal difference at the hot inlet is 6. -/
theorem measurements :
    0 < 3*ell/2 ∧ 0 < 2*ell ∧ z (1/3) (3*ell/2) 1 ≠ 0 ∧
    z (3/2) (2*ell) 1 ≠ 0 ∧ plus 1 = 3 ∧ minus 1 = 3 ∧
    9 - plus 1 / 3 = 8 ∧ 9 - minus 1 / (2/3) = 9/2 := by
  have he := ell_bounds.1
  rw [plus_data.1, minus_data.1, plus, minus, duty, duty,
    plus_data.2.2, minus_data.2.2]
  norm_num
  constructor <;> linarith

private theorem at_unit (h k : ℝ) (hk : k ≠ 0)
    (he : 1 - exp (-z h k 1) ≠ 0) (hg : G h k 1 = 3) :
    HasDerivAt (duty h k)
      ((1 - exp (-z h k 1) - z h k 1 * exp (-z h k 1)) /
        (1 - exp (-z h k 1))^2) 1 := by
  have hz : HasDerivAt (z h k) (-k) 1 := by
    simpa only [z, one_pow, inv_one, mul_neg, mul_one] using
      ((hasDerivAt_inv (show (1:ℝ) ≠ 0 by norm_num)).sub_const h).const_mul k
  have hd := (HasDerivAt.const_sub 1 hz.neg.exp).const_mul k
  have hG := (hz.div hd (mul_ne_zero hk he)).const_add h
  have hn : G h k 1 ≠ 0 := by rw [hg]; norm_num
  convert (hasDerivAt_const (1:ℝ) (9:ℝ)).div hG hn using 1
  unfold G at hg
  simp only [hg]
  field_simp
  ring

theorem plus_slope : HasDerivAt plus (4-12*ell) 1 := by
  have hk : 3*ell/2 ≠ 0 := by linarith [ell_bounds.1]
  have hd := at_unit (1/3) _ hk (by rw [plus_data.1, plus_data.2.1]; norm_num)
    plus_data.2.2
  rw [plus_data.1, plus_data.2.1] at hd
  convert hd using 1
  ring

theorem minus_slope : HasDerivAt minus (12*ell-3) 1 := by
  have hk : 2*ell ≠ 0 := by linarith [ell_bounds.1]
  have hd := at_unit (3/2) _ hk (by rw [minus_data.1, minus_data.2.1]; norm_num)
    minus_data.2.2
  rw [minus_data.1, minus_data.2.1] at hd
  convert hd using 1
  ring

def total (p q : ℝ → ℝ) (w : ℝ) := p w + q (2-w)

private theorem transfer {p q : ℝ → ℝ} {a b : ℝ}
    (hp : HasDerivAt p a 1) (hq : HasDerivAt q b 1) :
    HasDerivAt (total p q) (a-b) 1 := by
  have hs := HasDerivAt.const_sub 2 (hasDerivAt_id' (1:ℝ))
  have hq' : HasDerivAt q b (2-(1:ℝ)) := by norm_num; exact hq
  convert hp.add (hq'.comp 1 hs) using 1
  ring

/-- With total cold flow 2, interchanging the two modules preserves the
measured temperatures but reverses the direction of increasing total heat. -/
theorem opposite :
    plus 1 = minus 1 ∧ 0 < 7 - 24 * ell ∧
    HasDerivAt (total plus minus) (7 - 24 * ell) 1 ∧
    HasDerivAt (total minus plus) (-(7 - 24 * ell)) 1 := by
  obtain ⟨_, _, _, _, hp, hm, _⟩ := measurements
  refine ⟨hp.trans hm.symm, by linarith [ell_bounds.2], ?_, ?_⟩
  · convert transfer plus_slope minus_slope using 1
    ring
  · convert transfer minus_slope plus_slope using 1
    ring

#print axioms ell_bounds
#print axioms measurements
#print axioms plus_slope
#print axioms minus_slope
#print axioms opposite
end Ambiguity
