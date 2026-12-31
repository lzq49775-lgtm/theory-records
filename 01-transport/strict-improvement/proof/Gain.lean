import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Conditional interfaces for the strict-gain argument.
   This file does not assert the existence of the reference or rounding laws. -/
namespace Gain

-- v is degree, d the number of repeated columns, h the number of paid deadlines.
theorem repeatCases (v d h : ℕ) (hd : 0 < d) (hv : d ≤ v) (hh : h ≤ 2*d)
    (singleton : v = 1 → h ≤ 1) :
    (v = 1 ∧ d = 1 ∧ h = 1) ∨ (v = 2 ∧ d = 1 ∧ h = 2) ∨
    (3+h < v+3*d ∧ v ≤ 4*(v+3*d-(3+h)) ∧ d ≤ 2*(v+3*d-(3+h))) := by
  omega

theorem treeCredit (V R B roots loss Z : ℚ)
    (hR : V-4*R ≤ 4*roots) (hL : loss ≤ 3*B+6*R)
    (hZ : roots-loss ≤ Z) : V/4-7*R-3*B ≤ Z := by
  linarith

-- A single supporting line works on the entire half-line.
theorem keepCut (l t slope atL atT : ℚ) (ht : 0 ≤ t) (hs : 0 ≤ slope)
    (hc : l*slope = 0) (hp : 0 ≤ atL)
    (support : atL + (t-l)*slope ≤ atT) : 0 ≤ atT := by
  linarith [mul_nonneg ht hs]

theorem deletePlan (φ t mass cols w : ℚ) (hm : 0 ≤ mass)
    (hφ : 0 ≤ φ) (hw : -cols*t ≤ w) :
    0 ≤ φ + mass*w + (cols*mass)*t := by
  linarith [mul_le_mul_of_nonneg_left hw hm]

theorem vacancy (left right both blocked x τ δ : ℚ) (hl : left ≤ 1/2)
    (hr : right ≤ 1/2) (hb : x/2 ≤ both) (hc : blocked ≤ 2*δ)
    (hx : τ ≤ x) (hu : x ≤ 1) (hd : δ = τ/8) (hn : 0 ≤ τ) :
    δ*x ≤ 1-left-right+both-blocked := by
  subst δ
  linarith [mul_le_mul_of_nonneg_left hu hn]

theorem repair (old inserted high excess low : ℚ)
    (hOld : old ≤ 1) (hEx : excess ≤ old+inserted-1)
    (hh : high ≤ 1/4 + 1/2) (hL : old+inserted = high+low) :
    excess ≤ inserted ∧ excess ≤ low := by
  constructor <;> linarith

-- T is a bound on the sum of target prices. B stands for r*u.
theorem concentrate (T U B C τ δ a loss repairCost : ℚ)
    (hT : T ≤ 10*C*U+3*B) (hu : 0 ≤ U) (hb : 0 ≤ B)
    (ha : 0 ≤ a) (ht : 0 ≤ τ) (hd : 0 ≤ δ)
    (hscale : τ*C = a/128) (hsmall : δ*τ ≤ 1/2)
    (hrepair : repairCost ≤ 3*δ*a*U/256)
    (hloss : loss ≤ 2*δ*τ*T+repairCost) :
    δ*a*U/2-4*B ≤ δ*a*U-loss := by
  have hh := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2*δ*τ by positivity)
  have he := congrArg (fun z : ℚ => 20*δ*z*U) hscale
  dsimp at he
  linarith [mul_le_mul_of_nonneg_right hsmall hb,
    show 0 ≤ δ*a*U by positivity]

-- The signed recovery identity in the three-column case.
theorem recover (φ l α z : ℚ) (hp : 0 ≤ φ) (hz : -3*l*α ≤ z) :
    0 ≤ φ+3*α*l+z := by linarith

def κ : ℚ := 1/2^155
def γ : ℚ := 1/2^165

-- The weights are determined by balancing the two coefficients of 1/3.
-- This holds for arbitrary k and g with 0 <= k <= 1/2.
theorem weighted (A X V Z S k g : ℚ)
    (hk : 0 ≤ k) (hu : k ≤ 1/2)
    (hA : A ≤ S) (hX : X/2+k*A-g*V ≤ S) (hS : Z/20 ≤ S) :
    (A+X)/3 - 2*g*V/3 + k*Z/30 ≤ S := by
  have hp := mul_le_mul_of_nonneg_left hA (show 0 ≤ (1-2*k)/3 by linarith)
  have hm := mul_le_mul_of_nonneg_left hX (show (0:ℚ) ≤ 2/3 by norm_num)
  have ht := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2*k/3 by linarith)
  linarith only [hp, hm, ht]

-- Keep the exact surplus in each coordinate before dropping nonnegative terms.
theorem creditExpansion (A X V R L E Z S k g : ℚ) (hk : 0 ≤ k)
    (hratio : k = 1024*g)
    (hw : (A+X)/3 - 2*g*V/3 + k*Z/30 ≤ S)
    (hz : V/4-7*R-3*(E+L) ≤ Z) :
    (118/15)*g*V + (1/3-7*k/30)*R + (1/3-k/10)*(E+L)
    ≤ S-(A+X)/3+(R+L+E)/3 := by
  have ht := mul_le_mul_of_nonneg_left hz (show 0 ≤ k/30 by linarith only [hk])
  have hv := congrArg (fun t : ℚ => t*V) hratio
  dsimp at hv
  linarith only [ht, hv, hw]

theorem netCredit (A X V R L E Z S : ℚ)
    (hV : 0 ≤ V) (hE : 0 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hA : A ≤ S) (hX : X/2+κ*A-γ*V ≤ S)
    (hZ : V/4-7*R-3*(E+L) ≤ Z) (hS : Z/20 ≤ S) :
    (A+X)/3 + γ*V ≤ S+(R+L)/3+E/3 := by
  have hk : 0 ≤ κ := by norm_num [κ]
  have hw := weighted A X V Z S κ γ hk (by norm_num [κ]) hA hX hS
  have hexp := creditExpansion A X V R L E Z S κ γ hk (by norm_num [κ, γ]) hw hZ
  have h₁ := mul_nonneg (show 0 ≤ 1/3-7*κ/30 by norm_num [κ]) hR
  have h₂ := mul_nonneg (show 0 ≤ 1/3-κ/10 by norm_num [κ]) (add_nonneg hE hL)
  have h₃ := mul_nonneg (show 0 ≤ γ by norm_num [γ]) hV
  linarith only [hexp, h₁, h₂, h₃]

theorem block (V U D E L R A X Z S F Q G H cost : ℚ)
    (hV : 0 ≤ V) (hE : 0 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hA : A ≤ S) (hX : X/2+κ*A-γ*V ≤ S)
    (hZ : V/4-7*R-3*(E+L) ≤ Z) (hS : Z/20 ≤ S)
    (hF : F ≤ U) (hQ : Q ≤ E+V-D-L)
    (hY : 3*U-V-3*D+R-2*(E+L) ≤ A+X)
    (hc : cost ≤ F+Q-S+4*G/H) :
    cost ≤ (4/3-γ)*V+2*E+4*G/H := by
  linarith [netCredit A X V R L E Z S hV hE hR hL hA hX hZ hS]

theorem finalRatio :
    let H : ℚ := 2^172
    let ρ := 1+1/H
    let ξ := ρ/H
    (4/3-γ)*ρ+2*ξ+4*(1+ρ+ξ)/H ≤ 4/3-1/2^166 := by
  norm_num [γ]

def mark (b l lam : ℚ) : ℚ := if l < b then 1 else if b = l then lam else 0

theorem hingeSupport (b l t lam : ℚ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    max (b-l) 0 - (t-l) * mark b l lam ≤ max (b-t) 0 := by
  unfold mark
  split
  · rw [max_eq_left (by linarith : 0 ≤ b-l)]
    linarith [le_max_left (b-t) (0 : ℚ)]
  split
  · subst b
    rw [sub_self, max_self]
    rcases le_total t l with h | h
    · linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h), le_max_left (l-t) (0 : ℚ)]
    · linarith [mul_nonneg (sub_nonneg.mpr h) h0, le_max_right (l-t) (0 : ℚ)]
  · rw [max_eq_right (by linarith : b-l ≤ 0)]
    linarith [le_max_right (b-t) (0 : ℚ)]

-- Any nonnegative hinge expansion after a move. The same interpolation
-- coefficient, value lower bound and complementary slope control every cut.
theorem allCuts {I : Type} (s : Finset I) (b w : I → ℚ) (k a l lam : ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hv : 0 ≤ k*l-a + ∑ i ∈ s, w i * max (b i-l) 0)
    (hs : 0 ≤ k - ∑ i ∈ s, w i * mark (b i) l lam)
    (hc : l * (k - ∑ i ∈ s, w i * mark (b i) l lam) = 0)
    (t : ℚ) (ht : 0 ≤ t) : 0 ≤ k*t-a + ∑ i ∈ s, w i * max (b i-t) 0 := by
  have bound : (∑ i ∈ s, w i * max (b i-l) 0) -
        (t-l)*(∑ i ∈ s, w i * mark (b i) l lam) ≤
        ∑ i ∈ s, w i * max (b i-t) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum ?_
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (hingeSupport (b i) l t lam h0 h1) (hw i hi)]
  exact keepCut l t _ _ _ ht hs hc hv (by linarith only [bound])

-- Price-weighted aggregate for all light bands. rowCharge is the sum
-- of active-row counts times the band price, and tightMass is frozen.
theorem closure (U β rowCharge tightMass slotCharge cols rows T B : ℚ)
    (hu : 0 ≤ U) (hp : 0 < β) (hb : β ≤ 1)
    (hr : rowCharge ≤ 4*U/β) (hm : tightMass ≤ U) (hs : slotCharge ≤ 2*B)
    (hc : cols ≤ rowCharge+4*tightMass+slotCharge)
    (ha : rows ≤ U/β) (ht : T ≤ rows+cols+B) : T ≤ 10*(1/β)*U+3*B := by
  have h : U ≤ U/β := (le_div_iff₀ hp).2 (by linarith [mul_le_mul_of_nonneg_left hb hu])
  simp only [div_eq_mul_inv] at *
  linarith

end Gain
