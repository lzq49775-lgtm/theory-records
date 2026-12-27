import Trial
import Symmetry
import Partition

/-! Exact primitives of matched continuously differentiable transitions.
The comparison is stated in terms of primitive increments. -/
namespace Diode.Smooth
noncomputable section
open Material

def unit (z : ℝ) := max 0 (min 1 ((z+1)/2))
def poly (z : ℝ) := z^3*(2-z)
def ramp (z : ℝ) := poly (unit z)+max (z-1) 0
def P (x : ℝ) := ramp (4*(x-16))/4
def Q (x : ℝ) := ramp (16*(x-17))/16

def K : Material → ℝ → ℝ
  | A,x => x
  | B,x => x+63*(P x-Q x)
  | C,x => x+63*P x

variable {x X z : ℝ}

theorem range (z : ℝ) : 0 ≤ unit z ∧ unit z ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem mono : Monotone ramp := by
  intro x y h
  have t : unit x ≤ unit y := max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have l := (range x).1
  have r := (range y).2
  have w := (range y).1
  have d : 0 ≤ (2-unit y)*(unit y^2+unit y*unit x) +
      (2-unit y-unit x)*unit x^2 :=
    add_nonneg (mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (mul_nonneg w l)))
      (mul_nonneg (by linarith) (sq_nonneg _))
  have a : poly (unit x) ≤ poly (unit y) := by
    unfold poly
    linarith only [mul_nonneg (sub_nonneg.mpr t) d]
  exact add_le_add a (max_le_max (sub_le_sub_right h _) le_rfl)

theorem left (h : z ≤ -1) : ramp z=0 := by
  unfold ramp unit
  rw [min_eq_right (by linarith : (z+1)/2 ≤ 1),max_eq_left (by linarith : (z+1)/2 ≤ 0),
      max_eq_right (by linarith : z-1 ≤ 0)]
  norm_num [poly]

theorem right (h : 1 ≤ z) : ramp z=z := by
  unfold ramp unit
  rw [min_eq_left (by linarith : 1 ≤ (z+1)/2),max_eq_right zero_le_one,
    max_eq_left (by linarith : 0 ≤ z-1)]
  unfold poly;ring

theorem middle (a : -1 ≤ z) (b : z ≤ 1) :
    ramp z = z/2+3*z^2/8-z^4/16+3/16 := by
  unfold ramp unit
  rw [min_eq_right (by linarith : (z+1)/2 ≤ 1),max_eq_right (by linarith : 0 ≤ (z+1)/2),
    max_eq_right (by linarith : z-1 ≤ 0)]
  unfold poly;ring

theorem mirror (z : ℝ) : ramp z - ramp (-z)=z := by
  rcases le_or_gt z (-1) with a|a
  · rw [left a,right (by linarith)];ring
  rcases le_or_gt 1 z with b|b
  · rw [right b,left (by linarith)];ring
  rw [middle a.le b.le,middle (by linarith) (by linarith)];ring

theorem pLow (h : x ≤ 63/4) : P x=0 := by
  unfold P;rw [left (by linarith)];ring

theorem pHigh (h : 65/4 ≤ x) : P x=x-16 := by
  unfold P;rw [right (by linarith)];ring

theorem qLow (h : x ≤ 271/16) : Q x=0 := by
  unfold Q;rw [left (by linarith)];ring

theorem qHigh (h : 273/16 ≤ x) : Q x=x-17 := by
  unfold Q;rw [right (by linarith)];ring

theorem pRange (o : x ≤ X) : 0 ≤ P X-P x ∧ P X-P x ≤ X-x := by
  unfold P
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (mono (by linarith)) (by norm_num))
  have h := mono (show -(4*(X-16)) ≤ -(4*(x-16)) by linarith)
  linarith only [h,mirror (4*(x-16)),mirror (4*(X-16))]

theorem qRange (o : x ≤ X) : 0 ≤ Q X-Q x ∧ Q X-Q x ≤ X-x := by
  unfold Q
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right (mono (by linarith)) (by norm_num))
  have h := mono (show -(16*(X-17)) ≤ -(16*(x-17)) by linarith)
  linarith only [h,mirror (16*(x-17)),mirror (16*(X-17))]

theorem order (o : x ≤ X) :
    X-x ≤ K B X-K B x ∧ K B X-K B x ≤ K C X-K C x ∧ K C X-K C x ≤ 64*(X-x) := by
  have a := pRange o
  have b := qRange o
  have t : Q X-Q x ≤ P X-P x := by
    rcases le_or_gt X (65/4) with l|l
    · rw [qLow (by linarith : X ≤ 271/16),qLow (by linarith : x ≤ 271/16)]
      linarith only [a.1]
    rcases le_or_gt (65/4) x with r|r
    · rw [pHigh l.le,pHigh r];linarith only [b.2]
    have g := (pRange r.le).1
    have j := (qRange l.le).2
    rw [qLow (by linarith : x ≤ 271/16),pHigh l.le]
    rw [pHigh le_rfl] at g
    rw [qLow (by norm_num : (65:ℝ)/4 ≤ 271/16)] at j
    linarith only [g,j]
  simp only [K]
  exact ⟨by linarith only [t],by linarith only [b.1],by linarith only [a.2]⟩

theorem strict (m : Material) : StrictMono (K m) := by
  intro a b h
  obtain ⟨u,v,_⟩ := order h.le
  cases m with
  | A => exact h
  | B => linarith only [h,u]
  | C => linarith only [h,u,v]

theorem cont : Continuous (K C) := by
  change Continuous (fun x : ℝ => x+63*(ramp (4*(x-16))/4))
  have cu : Continuous unit :=
    continuous_const.max (continuous_const.min ((continuous_id.add continuous_const).div_const _))
  have h : Continuous ramp := by
    unfold ramp poly
    exact ((cu.pow 3).mul (continuous_const.sub cu)).add
      ((continuous_id.sub continuous_const).max continuous_const)
  exact continuous_id.add (continuous_const.mul
    ((h.comp (continuous_const.mul (continuous_id.sub continuous_const))).div_const _))

theorem masses : K A 21=21 ∧ K B 21=84 ∧ K C 21=336 ∧ ∀ m, K m 0=0 := by
  refine ⟨rfl,?_,?_,?_⟩
  · rw [K,pHigh (by norm_num),qHigh (by norm_num)];norm_num
  · rw [K,pHigh (by norm_num)];norm_num
  intro m
  cases m <;> simp [K,pLow (by norm_num : (0:ℝ) ≤ 63/4),qLow (by norm_num : (0:ℝ) ≤ 271/16)]

end
end Diode.Smooth

