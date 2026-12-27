import ChainCap

/-! An exact short chain. Temperatures below the first break use the
common law one. The first band has width 9n and every other band width 3. -/
namespace Diode.Bands.Short
noncomputable section
open Pattern
variable {n k i j : ℕ} (h : 0 < n)

def left (n k i : ℕ) := ((n:ℝ)-i)*(3*chainCap n k/5)
def right (n k j : ℕ) := ((n:ℝ)-j)*(15/chainCap n k)

include h

theorem first_width : (halfFamily n h).A=9*n := by simp only [halfFamily,A];ring

theorem next_width (j : ℕ) : (halfFamily n h).start (j+1)-(halfFamily n h).start j=3 := by
  unfold start
  push_cast
  simp only [halfFamily,p]
  ring

theorem base (m : Bool) {x : ℝ} (l : 0 ≤ x) (r : x ≤ 9*(n:ℝ)) :
    (halfFamily n h).table.K m x - (halfFamily n h).table.K m 0=x := by
  have a : x ≤ (halfFamily n h).table.T (0+1) := by rw [(halfFamily n h).atOne,first_width];exact r
  have q := (halfFamily n h).table.cell m (i:=0) (halfFamily n h).table.pos (halfFamily n h).table.zero.le (l.trans a)
    ((halfFamily n h).table.zero.le.trans l) a
  change _=1*(x-0) at q
  rwa [one_mul,sub_zero] at q

theorem outer (m : Bool) (hi : i < n) :
    (halfFamily n h).table.K m ((halfFamily n h).start (i+1))-(halfFamily n h).table.K m ((halfFamily n h).start i)=
      (if m=bit (i+1) then (3:ℝ)/5 else 15) := by
  have o := (halfFamily n h).startInc (Nat.lt_succ_self i)
  have q : (halfFamily n h).table.K m ((halfFamily n h).start (i+1))-(halfFamily n h).table.K m ((halfFamily n h).start i)=
      (halfFamily n h).table.k m (i+1)*((halfFamily n h).start (i+1)-(halfFamily n h).start i) :=
    (halfFamily n h).table.cell m (i:=i+1) (Nat.succ_lt_succ hi) le_rfl o.le o.le le_rfl
  rw [q,next_width]
  simp only [halfFamily,table,Nat.succ_ne_zero,if_false,amp]
  split <;> norm_num

theorem pairs (q : ℕ) (hq : 2*q ≤ n) :
    (halfFamily n h).table.K (bit 1) ((halfFamily n h).start (2*q))-(halfFamily n h).table.K (bit 1) 0=
      9*(n:ℝ)+(39/5)*(2*q) := by
  induction q with
  | zero =>
    rw [Nat.mul_zero,show (halfFamily n h).start 0=9*n by simp [start,first_width h]]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact base h _ (by positivity) le_rfl
  | succ q ih =>
    have g := ih (by omega)
    have a := outer h (bit 1) (show 2*q < n by omega)
    have b := outer h (bit 1) (show 2*q+1 < n by omega)
    have yes : bit 1=bit (2*q+1) := by simp only [bit,decide_eq_decide];omega
    have no : bit 1≠bit (2*q+1+1) := by simp only [bit,ne_eq,decide_eq_decide];omega
    rw [if_pos yes] at a
    rw [if_neg no] at b
    rw [show 2*(q+1)=2*q+1+1 by omega]
    push_cast
    linarith only [g,a,b]

theorem first_band :
    (halfFamily n h).table.K (bit 1) ((halfFamily n h).start 1)-(halfFamily n h).table.K (bit 1) 0=9*(n:ℝ)+3/5 := by
  have a := outer h (bit 1) h
  rw [if_pos rfl] at a
  have b := pairs h 0 (by omega)
  norm_num at a b
  linarith only [a,b]

theorem rate (hk : k ≤ n) :
    7/4 ≤ chainCap n k ∧ chainCap n k ≤ 5/2 := by
  refine ⟨chain_floor n h hk, sub_le_self _ ?_⟩
  positivity

theorem left_range (hk : k ≤ n) (hi : i ≤ n) :
    0 ≤ left n k i ∧ left n k i ≤ 9*(n:ℝ) := by
  have a := rate h hk
  have b : (i:ℝ) ≤ n := by exact_mod_cast hi
  have z : (0:ℝ) < n := by exact_mod_cast h
  unfold left
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  have w := mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr b)
  linarith only [z,w,Nat.cast_nonneg (α:=ℝ) i]

theorem right_range (hk : k ≤ n) (hi : i ≤ n) :
    0 ≤ right n k i ∧ right n k i ≤ 9*(n:ℝ) := by
  have a := (rate h hk).1
  have b : (i:ℝ) ≤ n := by exact_mod_cast hi
  have c : 0 < chainCap n k := by linarith
  have z : (0:ℝ) < n := by exact_mod_cast h
  unfold right
  rw [← mul_div_assoc]
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by norm_num)) c.le
  apply (div_le_iff₀ c).mpr
  linarith only [z,mul_le_mul_of_nonneg_left a z.le,Nat.cast_nonneg (α:=ℝ) i]

end
end Diode.Bands.Short

