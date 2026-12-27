import Medium
import Loss

/-! An alternating pair specified by primitive increments. No step-law
assumption is used inside an outer band. The common lower primitive is
denoted by floorK. -/
namespace Diode.Bands
noncomputable section
open Pattern
namespace Wide
def highs (m : Bool) (i : ℕ) := if m then (i+1)/2 else i/2

theorem high_step (m : Bool) (i : ℕ) :
    highs m (i+1)=highs m i+(if m=bit (i+1) then 0 else 1) := by
  cases m <;> simp [highs,bit] <;> split <;> omega

theorem combine (i : ℕ) : highs false i+highs true i=i := by
  simp [highs]
  omega

theorem between (i : ℕ) :
    highs false i ≤ highs true i ∧ highs true i ≤ highs false i+1 := by
  simp [highs]
  omega


def remPairs (n p : ℕ) := (n+1-p)/2
def pairs (n p : ℕ) := min (p/2) n
def used (n p : ℕ) := if p ≤ n then p else 2*pairs n p

theorem spend (n p : ℕ) : used n p ≤ p ∧ used n p ≤ 2*n := by
  unfold used pairs
  split <;> omega

end Wide

structure Alternating where
  d : Medium Bool
  n : ℕ
  hn : 0 < n
  A : ℝ
  l : ℝ
  D : ℝ
  lp : 0 < l
  dp : 0 < D
  wide : n*(l+5*D/2) < A
  cut : ℕ → ℝ
  inc : StrictMono cut
  start : cut 0=A
  finish : cut n=d.L
  common : ∀ m x, 0 ≤ x → x ≤ A → d.K m x=x
  step : ∀ m i, i < n → d.K m (cut (i+1))-d.K m (cut i)=
    (if m=bit (i+1) then l else l+D)
  floorK : ℝ → ℝ
  mono : Monotone floorK
  zero : floorK 0=0
  atCut : ∀ i, i ≤ n → floorK (cut i)=A+i*l
  below : ∀ m x y, 0 ≤ x → x ≤ y → y ≤ d.L → floorK y-floorK x ≤ d.K m y-d.K m x

namespace Alternating
open Wide
variable (s : Alternating) {i : ℕ}

def B := s.A+s.n*s.l
def diff (x : ℝ) := s.d.K true x-s.d.K false x
def mid (x : ℝ) := (s.d.K true x+s.d.K false x)/2
def top (x : ℝ) := s.d.K true x+s.d.K false x-s.floorK x

theorem np : (0:ℝ)<s.n := by exact_mod_cast s.hn
theorem nd : 0 < s.n*s.D := mul_pos s.np s.dp
theorem nl : 0 < s.n*s.l := mul_pos s.np s.lp
theorem roomy : s.n*(s.l+s.D)<s.A := by linarith only [s.wide,s.nd]
theorem ap : 0 < s.A := (mul_pos s.np (add_pos s.lp s.dp)).trans s.roomy
theorem bp : 0 < s.B := add_pos s.ap s.nl
theorem cut_pos (i : ℕ) : 0<s.cut i := by
  have w := s.inc.monotone (Nat.zero_le i)
  rw [s.start] at w
  exact s.ap.trans_le w

theorem k0 (m : Bool) : s.d.K m 0=0 := s.common m _ le_rfl s.ap.le

theorem coordinate (m : Bool) (hi : i ≤ s.n) :
    s.d.K m (s.cut i) = s.A+i*s.l+s.D*(highs m i:ℝ) := by
  induction i with
  | zero =>
    have cnt : highs m 0=0 := by cases m <;> rfl
    rw [s.start,s.common m _ s.ap.le le_rfl,cnt]
    norm_num
  | succ i ih =>
    have a := ih (by omega)
    have b := s.step m i hi
    rw [high_step,Nat.cast_add,Nat.cast_succ]
    by_cases u : m=bit (i+1)
    · rw [if_pos u] at b ⊢
      push_cast;linarith only [a,b]
    rw [if_neg u] at b ⊢
    push_cast;linarith only [a,b]

theorem mass (m : Bool) :
    s.d.K m s.d.L=s.B+s.D*(highs m s.n:ℝ) := by
  rw [← s.finish]
  exact s.coordinate m le_rfl

theorem sum_total : s.d.K true s.d.L+s.d.K false s.d.L=2*s.B+s.n*s.D := by
  have a : (highs false s.n:ℝ)+highs true s.n=s.n := by exact_mod_cast combine s.n
  rw [s.mass,s.mass]
  linarith only [congrArg (fun z => s.D*z) a]

theorem low_total : s.floorK s.d.L=s.B := by
  rw [← s.finish];exact s.atCut _ le_rfl

theorem top_total : s.top s.d.L-s.top 0=s.B+s.n*s.D := by
  rw [top,top,s.k0,s.k0,s.zero,s.sum_total,s.low_total]
  ring

theorem larger (m : Bool) (x y : ℝ) (l : 0 ≤ x) (o : x ≤ y) (r : y ≤ s.d.L) :
    s.d.K m y-s.d.K m x ≤ s.top y-s.top x := by
  unfold top
  cases m
  · linarith only [s.below true x y l o r]
  linarith only [s.below false x y l o r]

end Alternating
end
end Diode.Bands

