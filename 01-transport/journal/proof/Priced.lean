import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Arithmetic and conditional lemmas for the priced cancellation argument.
   The incidence assignment, probability law and packing algorithm are paper proofs. -/
namespace Priced

theorem fourCells (w p q : ℚ) :
    2*w+p+q ≤ 3*w+max (p+q-w) 0 := by
  linarith [le_max_left (p+q-w) (0:ℚ)]

theorem treeCredit (V P T R B Z : ℚ) (hr : 0 ≤ R)
    (root : V ≤ 3*P+T+4*R) (stops : P-6*R-3*B ≤ Z) :
    V/3-T/3-8*R-3*B ≤ Z := by linarith

theorem coreExclusions : 2*7 > (7:ℕ)^2/4 ∧ ¬ 5 ∣ (3:ℕ)*21 := by decide

theorem deletionCut (φ t m p k w : ℚ) (hφ : 0 ≤ φ) (hm : 0 ≤ m)
    (hw : -(p-k)*t ≤ w) : 0 ≤ φ + m*w + m*(p-k)*t := by
  linarith only [hφ, mul_le_mul_of_nonneg_left hw hm]

theorem deletionPrice (profit pre qty w p m : ℚ)
    (hp : profit = qty-pre) (hb : pre = (p-1)*w) :
    m*profit + m*(p*w-qty) = m*w := by
  rw [hp,hb]
  ring

theorem quantileTotal {I : Type} (s : Finset I) (q cost : I → ℚ) (U : ℚ)
    (hq : ∀ j ∈ s, 31/32*q j ≤ cost j) (hb : ∑ j ∈ s, cost j ≤ 2*U) :
    ∑ j ∈ s, q j ≤ (64/31)*U := by
  have h := le_trans (Finset.sum_le_sum hq) hb
  rw [← Finset.mul_sum] at h
  linarith

theorem smallCharge {I : Type} (s : Finset I) (x price : I → ℚ) (d B : ℚ)
    (hd : 0 ≤ d) (hp : ∀ i ∈ s, 0 ≤ price i)
    (hs : ∀ i ∈ s, x i ≤ 4*d) (bound : ∑ i ∈ s, price i ≤ B) :
    ∑ i ∈ s, d*x i*price i ≤ 4*d^2*B := by
  calc
    _ ≤ ∑ i ∈ s, 4*d^2*price i := by
      refine Finset.sum_le_sum ?_
      intro i hi
      apply mul_le_mul_of_nonneg_right _ (hp i hi)
      linarith only [mul_le_mul_of_nonneg_left (hs i hi) hd]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left bound (mul_nonneg (by norm_num) (sq_nonneg d))

theorem heavyAvailability (x d : ℚ) (hd : 0 ≤ d) (hx : 4*d ≤ x) :
    d*x ≤ x/2-2*d*(1-x) := by
  have pos : 0 ≤ x := by linarith
  linarith [mul_nonneg hd pos]

theorem lightAvailability (x d : ℚ) (hn : 0 ≤ d) (h : d ≤ 1/1024)
    (hx : x ≤ 1) : d*x ≤ (1-(31:ℚ)/32)/2 - 2*d := by
  linarith [mul_le_mul_of_nonneg_left hx hn]

-- Overlap of two hits is paid only once in the cancellation probability.
theorem doubleHit (w q₁ q₂ a b overlap : ℚ)
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ overlap)
    (h₁ : w ≤ q₁) (h₂ : w ≤ q₂) :
    w*(a+b-overlap) ≤ q₁*a+q₂*b := by
  linarith [mul_nonneg hw hz, mul_le_mul_of_nonneg_right h₁ ha,
    mul_le_mul_of_nonneg_right h₂ hb]

def κ : ℚ := 63/2^23
def penalty : ℚ := 15/2^25
def Γ : ℚ := 1/2^23
def rate₁ : ℚ := 1/2^17
def rate₂ : ℚ := 1/2^10
def β : ℚ := 1/1024
def charge (d b : ℚ) := 4*d^2*(1/b + 2/((31:ℚ)/32))

theorem twoRuns (A₁ A₂ U P B S : ℚ) (hu : 0 ≤ U) (hb : 0 ≤ B)
    (ha : 0 ≤ A₂)
    (first : P/2+rate₁*A₁-charge rate₁ β*U-4*rate₁^2*B ≤ S)
    (second : P/2+(rate₂-β/(2*(1-β)))*A₂-charge rate₂ 1*U-4*rate₂^2*B ≤ S) :
    P/2+κ*(A₁+A₂)-penalty*U-B ≤ S := by
  have mix := add_le_add (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℚ) ≤ 63/64))
    (mul_le_mul_of_nonneg_left second (by norm_num : (0:ℚ) ≤ 1/64))
  norm_num [rate₁, rate₂, charge, β, κ, penalty] at mix ⊢
  linarith only [mix, hu, hb, ha]

theorem weighted (A X Z V S : ℚ)
    (hA : A ≤ S) (hX : X/2+κ*A-penalty*V ≤ S) (hZ : Z/4 ≤ S) :
    (A+X)/3-2*penalty*V/3+κ*Z/6 ≤ S := by
  have ha := mul_le_mul_of_nonneg_left hA (show 0 ≤ (1-2*κ)/3 by norm_num [κ])
  have hx := mul_le_mul_of_nonneg_left hX (show (0:ℚ) ≤ 2/3 by norm_num)
  have hz := mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2*κ/3 by norm_num [κ])
  linarith only [ha,hx,hz]

theorem block (F U Qstar D V A X R L E T Z S M C : ℚ)
    (hr : 0 ≤ R) (hl : 0 ≤ L) (he : 0 ≤ E) (ht : 0 ≤ T)
    (hf : F ≤ U) (hq : Qstar ≤ V+E-D-L)
    (ledger : 3*U-V-3*D+R+T-2*(E+L) ≤ A+X)
    (trees : V/3-T/3-8*R-3*(E+L) ≤ Z)
    (hA : A ≤ S) (hX : X/2+κ*A-penalty*V ≤ S) (hZ : Z/4 ≤ S)
    (cost : C ≤ F+Qstar-S+M) : C ≤ (4/3-Γ)*V+2*E+M := by
  have hw := weighted A X Z V S hA hX hZ
  norm_num [κ, penalty, Γ] at hw ⊢
  linarith only [hr,hl,he,ht,hf,hq,ledger,trees,cost,hw]

theorem finalMargin :
    let h : ℚ := 1/2^29
    let ρ := 1+h
    let ξ := ρ*h
    let B := (4/3-Γ)*ρ+2*ξ+(1+ρ+ξ)*h
    4/3-B = (50728546299338031101:ℚ)/464227514732017603087171584 ∧
    B < 4/3-1/10^7 := by
  norm_num [Γ]

end Priced
