import OddLaw
namespace Diode.Odd
noncomputable section
open Material Bands
local instance : Fintype Material := ⟨{A,B,C},by intro m;cases m <;> simp⟩
local instance : Nonempty Material := ⟨A⟩

variable {t z : ℝ} {i n : ℕ}
theorem boundSlope (g : Good t z) (n i : ℕ) (m : Material) :
    slope n t z m i ≤ t * slope n t z (flip m) i := by
  have h := g.1
  have hz := g.2.1
  have hu := sub_pos.mpr g.2.2
  have hp : 0 < t := zero_lt_one.trans h
  have k (w : ℝ) (hw : 0 < w) : w ≤ t*w := by nlinarith
  have j (w : ℝ) (hw : 0 < w) : w ≤ t*(t*w) :=
    (k w hw).trans (k _ (mul_pos hp hw))
  cases m <;> simp only [flip,Three.flip,slope,W] <;> split_ifs <;>
    first | exact le_rfl | apply j;positivity | apply k;positivity

theorem sp (g : Good t z) (n : ℕ) :
    ∃ S, (tab n t z).Optimal S ∧ 1 ≤ S ∧ S ≤ t := by
  let d := tab n t z
  obtain ⟨S,e,_⟩ := d.limit
  have p := e.2.1.sp
  have l := e.2.2 _ _ p e.1 zero_lt_one
  refine ⟨S,e,le_trans ((one_le_div (lt_min e.1 zero_lt_one)).mpr
    ((min_le_left ..).trans (le_max_left ..))) l,?_⟩
  have lp := d.Lpos
  have len' : d.L = L n := len .. 
  rw [len'] at lp p
  suffices S ≤ t*1 by simpa using this
  apply p.localCompare d.strict (zero_lt_one.trans g.1) (fun x => L n-x)
    (a:=0) (b:=L n) _ le_rfl le_rfl lp.le (by simp) (by simp)
  intro m x y a b c
  have eq := revDrop g (flip m) a b c
  have ff : flip (flip m) = m := by cases m <;> rfl
  rw [ff] at eq
  have goal : K n t z m y-K n t z m x ≤ t*(K n t z (flip m) y-K n t z (flip m) x) := by
    rcases b.eq_or_lt with h|h
    · simp [h]
    apply traverse (P:=fun x y => K n t z m y-K n t z m x ≤
      t*(K n t z (flip m) y-K n t z (flip m) x)) (n:=2*n+1) d.ordered
      (fun _ _ _ _ _ p q => by linarith only [p,q]) _ (d.zero.trans_le a) h (c.trans len'.ge)
    intro i hi x y l o r
    change (i:ℝ) ≤ x at l
    change y ≤ ((i+1:ℕ):ℝ) at r
    rw [Nat.cast_add_one] at r
    have u : i ≤ 2*n := by omega
    rw [cell g m u l (o.le.trans r) (l.trans o.le) r,
      cell g (flip m) u l (o.le.trans r) (l.trans o.le) r,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (boundSlope g n i m) (sub_nonneg.mpr o.le)
  rw [← eq] at goal
  dsimp only [d,K] at goal ⊢
  linarith only [goal]
end
end Diode.Odd
