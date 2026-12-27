import Cuts

/-! Each link of a shortened chain has the same two currents. -/
namespace Diode.Bands.Short
noncomputable section
open Pattern
variable {n k i j : ℕ} (h : 0 < n) (hk : k ≤ n)

private theorem build {x y X Y T : ℝ} (m : Bool) (order : Y < y)
    (ratio : (halfFamily n h).table.K m X-(halfFamily n h).table.K m x=
      T*((halfFamily n h).table.K m y-(halfFamily n h).table.K m Y)) :
    Sized (halfFamily n h).table.K false 1 x X y Y T 1 := by
  have t := sub_pos.mpr ((halfFamily n h).table.strict m order)
  have z := Sized.rod (K:=(halfFamily n h).table.K) (par:=false) m _ (one_div_pos.mpr t)
    x X y Y
  rw [ratio,one_div_mul_cancel t.ne',mul_left_comm,one_div_mul_cancel t.ne',mul_one] at z
  exact z

include hk

theorem before (p : i < n) :
    Sized (halfFamily n h).table.K false 1 (left n k (i+1)) (left n k i)
      ((halfFamily n h).start (i+1)) ((halfFamily n h).start i) (chainCap n k) 1 := by
  apply build h (bit (i+1)) ((halfFamily n h).startInc (Nat.lt_succ_self i))
  have a := left_range h hk p.le
  have b := left_range h hk p
  have l := base h (bit (i+1)) a.1 a.2
  have r := base h (bit (i+1)) b.1 b.2
  rw [outer h _ p,if_pos rfl]
  unfold left at *
  push_cast at *
  linarith only [l,r]

theorem after (p : j < n) :
    Sized (halfFamily n h).table.K false 1 ((halfFamily n h).start j)
      ((halfFamily n h).start (j+1)) (right n k j) (right n k (j+1)) (chainCap n k) 1 := by
  let m := !(bit (j+1))
  have neq : m ≠ bit (j+1) := by simp [m]
  have pos : 0 < chainCap n k := by linarith only [(rate h hk).1]
  have eq : right n k j-right n k (j+1)=15/chainCap n k := by
    unfold right;push_cast;ring
  apply build h m (sub_pos.mp (eq.symm ▸ div_pos (by norm_num : (0:ℝ)<15) pos :
      0 < right n k j-right n k (j+1)))
  have a := right_range h hk p.le
  have b := right_range h hk p
  have l := base h m a.1 a.2
  have r := base h m b.1 b.2
  rw [outer h m p,if_neg neq,show
    (halfFamily n h).table.K m (right n k j)-(halfFamily n h).table.K m (right n k (j+1))=
      15/chainCap n k by linarith only [l,r,eq]]
  field_simp

theorem central (even : ∃ q : ℕ, k=2*q) :
    Sized (halfFamily n h).table.K false 1 (left n k 1) ((halfFamily n h).start k)
      ((halfFamily n h).start 1) (right n k k) (chainCap n k) 1 := by
  let s := halfFamily n h
  have a := left_range h hk h
  have b := right_range h hk hk
  have high : 9*(n:ℝ) < s.start 1 := by
    have u := s.startInc (by decide : 0 < 1)
    simpa [start,first_width h,s] using u
  apply build h (bit 1) (b.2.trans_lt high)
  have l := base h (bit 1) a.1 a.2
  have r := base h (bit 1) b.1 b.2
  have H : s.table.K (bit 1) (s.start k)-s.table.K (bit 1) 0 =
      9*(n:ℝ)+(39/5)*k := by
    obtain ⟨q,rfl⟩ := even
    simpa only [Nat.cast_mul,Nat.cast_ofNat,s] using pairs h q hk
  have top := first_band h
  have p : 0 < chainCap n k := by linarith only [(rate h hk).1]
  have z : (0:ℝ) < n := by exact_mod_cast h
  have main : chainCap n k*(48/5*n)=24*(n:ℝ)-36/5*k := by
    unfold chainCap
    field_simp
    ring
  have rr : chainCap n k*right n k k=((n:ℝ)-k)*15 := by
    unfold right
    field_simp
  have q : s.table.K (bit 1) (s.start 1)-s.table.K (bit 1) (right n k k)=
      9*(n:ℝ)+3/5-right n k k := by linarith only [top,r]
  have L : s.table.K (bit 1) (s.start k)-s.table.K (bit 1) (left n k 1)=
      9*(n:ℝ)+39/5*k-((n:ℝ)-1)*(3*chainCap n k/5) := by
    unfold left at *
    push_cast at l
    linarith only [H,l]
  change s.table.K (bit 1) (s.start k)-s.table.K (bit 1) (left n k 1)=
    chainCap n k*(s.table.K (bit 1) (s.start 1)-s.table.K (bit 1) (right n k k))
  rw [L,q]
  linarith only [rr,main]

end
end Diode.Bands.Short

