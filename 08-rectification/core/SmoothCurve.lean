import Quintic
import GraphCurve

/-! Smooth primitives give exactly the same answer as the piecewise
constant example, for every number of rods. The common band is 23n,
the other bands have unit length and the surplus integral is eight. -/
namespace Diode.Bands.Quintic
noncomputable section
open Wide Pattern
variable {n i : ℕ}

def K (n : ℕ) (m : Bool) (x : ℝ) := x+surplus m (23*n) n x

def laws (n : ℕ) (h : 0 < n) : Medium Bool where
  K := K n
  L := 23*n+n
  Lpos := by positivity
  strict := fun m _ _ o => add_lt_add_of_lt_of_le o (increases m _ _ o.le)

theorem increments (m : Bool) (hi : i < n) :
    K n m (23*n+(i+1:ℕ))-K n m (23*n+i)=
    if m=bit (i+1) then 1 else (1:ℝ)+8 := by
  rw [K,K,endpoint m _ _ hi,endpoint m _ _ hi.le,high_step,Nat.cast_add,Nat.cast_succ]
  split <;> push_cast <;> ring

def profile (n : ℕ) (h : 0 < n) : Alternating where
  d := laws n h
  n := n
  hn := h
  A := 23*n
  l := 1
  D := 8
  lp := by norm_num
  dp := by norm_num
  wide := by
    have nn : (0:ℝ)<n := by exact_mod_cast h
    linarith only [nn]
  cut := fun i => 23*n+i
  inc := by
    intro i j o
    exact add_lt_add_left (by exact_mod_cast o : (i:ℝ)<j) _
  start := by simp
  finish := rfl
  common := by
    intro m x _ l
    change K n m x=x
    rw [K,before m _ _ l,add_zero]
  step := fun m _ hi => increments m hi
  floorK := id
  mono := monotone_id
  zero := rfl
  atCut := by intro i _;simp
  below := by
    intro m x y _ l _
    have g := increases m (23*n) n l
    change y-x ≤ K n m y-K n m x
    unfold K
    linarith only [g]

theorem formula (n : ℕ) (h : 0 < n) (p : ℕ) : (profile n h).rate p=answer n p := by
  have q : (profile n h).B=24*(n:ℝ) := by
    change 23*(n:ℝ)+n*1=_
    ring
  rw [Alternating.rate,Alternating.den,q]
  change 1+8*(pairs n p:ℝ)/(24*(n:ℝ)+8*(remPairs n p:ℝ))=answer n p
  unfold remPairs pairs answer
  rw [show (24:ℝ)*n+8*(((n+1-p)/2:ℕ):ℝ)=8*(3*(n:ℝ)+(((n+1-p)/2:ℕ):ℝ)) by ring]
  rw [mul_div_mul_left _ _ (by norm_num : (8:ℝ) ≠ 0)]

theorem exact_curve (n : ℕ) (h : 0 < n) (p : ℕ) (hp : 0 < p) :
    let d := laws n h
    used n p ≤ p ∧
    Sized d.K false (used n p) 0 d.L d.L 0 (answer n p) 1 ∧
    d.Built (used n p) (answer n p) 1 ∧ ratio (answer n p) 1=answer n p ∧
    ∀ (q : ℕ) (f r : ℝ), q ≤ p → d.Built q f r → ratio f r ≤ answer n p := by
  dsimp only
  rw [← formula n h p]
  exact (profile n h).all_budgets p hp

end
end Diode.Bands.Quintic

