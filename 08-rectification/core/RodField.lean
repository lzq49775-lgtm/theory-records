import RodPattern

/-! The optimal comparison has two steep flanks and a central interval. -/
namespace Diode.Bands.Pattern
noncomputable section
variable (s : Pattern) {k : ℕ} {a b : ℝ}
def F := field s.table.K s.reverse s.R

private theorem startCell (m : Bool) (l : 0 ≤ a) (o : a ≤ b) (r : b ≤ s.A) :
    s.table.K m b - s.table.K m a = b-a := by
  have top : s.table.T (0+1)=s.A := by
    change s.A+s.c*s.p*(0:ℕ)=s.A
    simp
  have z := s.table.cell m (i:=0) (Nat.succ_pos _) (x:=a) (X:=b)
    l ((o.trans r).trans_eq top.symm) (l.trans o) (r.trans_eq top.symm)
  change _=1*(b-a) at z
  rwa [one_mul] at z

private theorem outerCell (m : Bool) (hk : k < s.n)
    (l : s.A+s.c*s.p*k ≤ a) (o : a ≤ b) (r : b ≤ s.A+s.c*s.p*((k:ℝ)+1)) :
    s.table.K m b - s.table.K m a = (if m=bit (k+1) then 1/s.amp else s.amp)*(b-a) := by
  have cap : b ≤ s.table.T (k+1+1) := by
    change b ≤ s.A+s.c*s.p*((k+1:ℕ):ℝ)
    simpa only [Nat.cast_add,Nat.cast_one] using r
  exact s.table.cell m (i:=k+1) (Nat.succ_lt_succ hk) l (o.trans cap) (l.trans o) cap

theorem middle (m : Bool) (l : s.X ≤ a) (o : a ≤ b) (r : b ≤ s.A) :
    s.F m a = s.F m b := by
  rcases o.eq_or_lt with e|e
  · rw [e]
  have t : s.reverse a ≤ s.A := by
    rw [s.low l (o.trans r)]
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr l) s.pos.le)
  have u : 0 ≤ s.reverse b := by
    rw [s.low (l.trans o) r]
    have q := div_le_div_of_nonneg_right (sub_le_sub_right r s.X : b-s.X ≤ s.A-s.X) s.pos.le
    rw [s.align] at q
    linarith only [q,mul_pos (sq_pos_of_pos s.cp) s.xp]
  have p := s.startCell m (s.xp.le.trans l) o r
  have q := s.startCell m u (s.desc e).le t
  rw [s.low l (o.trans r),s.low (l.trans o) r] at q
  have z : s.R*(s.table.K m (s.A-(a-s.X)/s.R)-s.table.K m (s.A-(b-s.X)/s.R))=b-a := by
    rw [q]
    have hp := s.pos
    field_simp
  unfold F field
  rw [s.low l (o.trans r),s.low (l.trans o) r]
  linarith only [p,z]

private theorem firstRatio (m : Bool) (o : a < b) (h : s.table.K m b-s.table.K m a=b-a)
    (t : Bool) (q : s.table.K m (s.reverse a)-s.table.K m (s.reverse b)=
      (if m=t then 1/s.amp else s.amp)*(s.c*(b-a))) :
    s.F m b ≤ s.F m a ∧ (s.F m a = s.F m b ↔ m=t) := by
  have e : s.F m a-s.F m b =
      ((if m=t then 1/s.amp else s.amp)*s.amp-1)*(b-a) := by
    unfold F field
    have v := congrArg (fun x => s.R*x) q
    dsimp only at v
    unfold amp at *
    linarith only [v,h]
  by_cases k : m=t
  · rw [if_pos k,one_div_mul_cancel s.ap.ne',sub_self,zero_mul] at e
    exact ⟨(sub_eq_zero.mp e).ge,iff_of_true (sub_eq_zero.mp e) k⟩
  rw [if_neg k] at e
  have gt := sub_pos.mp (e.symm ▸ mul_pos
    (sub_pos.mpr (one_lt_mul_of_lt_of_le s.contrast s.contrast.le)) (sub_pos.mpr o) :
    0 < s.F m a-s.F m b)
  exact ⟨gt.le,iff_of_false gt.ne' k⟩

private theorem lastRatio (m : Bool) (o : a < b)
    (h : s.table.K m (s.reverse a)-s.table.K m (s.reverse b)=s.c*(b-a))
    (t : Bool) (q : s.table.K m b-s.table.K m a=
      (if m=t then 1/s.amp else s.amp)*(b-a)) :
    s.F m b ≤ s.F m a ∧ (s.F m a = s.F m b ↔ m≠t) := by
  have e : s.F m a-s.F m b =
      (s.amp-(if m=t then 1/s.amp else s.amp))*(b-a) := by
    unfold F field
    have v := congrArg (fun x => s.R*x) h
    dsimp only at v
    unfold amp at *
    linarith only [v,q]
  by_cases k : m=t
  · rw [if_pos k] at e
    have p : 1/s.amp < s.amp :=
      (div_lt_iff₀ s.ap).mpr (one_lt_mul_of_lt_of_le s.contrast s.contrast.le)
    have gt : s.F m b < s.F m a := by
      apply sub_pos.mp;rw [e];exact mul_pos (sub_pos.mpr p) (sub_pos.mpr o)
    exact ⟨gt.le,iff_of_false gt.ne' (not_not.mpr k)⟩
  rw [if_neg k,sub_self,zero_mul] at e
  exact ⟨(sub_eq_zero.mp e).ge,iff_of_true (sub_eq_zero.mp e) k⟩

theorem before (hk : k < s.n) (m : Bool)
    (l : s.node k ≤ a) (o : a < b) (r : b ≤ s.node (k+1)) :
    s.F m b ≤ s.F m a ∧ (s.F m a = s.F m b ↔ m = s.tag k) := by
  have g : b ≤ s.X := r.trans ((s.inc.monotone hk).trans_eq s.centre)
  have start := s.startCell m ((s.zero.ge.trans (s.inc.monotone (Nat.zero_le k))).trans l)
    o.le (g.trans s.sep'.le)
  have sa : s.reverse a=s.L-s.c*a := if_pos (o.le.trans g)
  have sb : s.reverse b=s.L-s.c*b := if_pos g
  rw [node,if_pos hk.le] at l
  rw [node,if_pos (show k+1 ≤ s.n from hk)] at r
  push_cast at r
  let j := s.n-k-1
  have u : (j:ℝ)=(s.n:ℝ)-k-1 := by
    unfold j;rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];norm_num
  have v : bit (j+1) = s.tag k := by
    unfold tag bit j
    simp only [decide_eq_decide];omega
  have low : s.A+s.c*s.p*j ≤ s.reverse b := by
    rw [sb,u];unfold L X
    linarith only [mul_le_mul_of_nonneg_left r s.cp.le]
  have up : s.reverse a ≤ s.A+s.c*s.p*((j:ℝ)+1) := by
    rw [sa,u];unfold L X
    linarith only [mul_le_mul_of_nonneg_left l s.cp.le]
  apply s.firstRatio m o start
  have w := s.outerCell m (k:=j) (by unfold j;omega) low (s.desc o).le up
  rw [v,show s.reverse a-s.reverse b=s.c*(b-a) by rw [sa,sb];ring] at w
  exact w

theorem after (lo : s.n ≤ k) (hi : k < 2*s.n) (m : Bool)
    (l : s.A+s.c*s.p*(k-(s.n:ℝ)) ≤ a) (o : a < b) (r : b ≤ s.node (k+1)) :
    s.F m b ≤ s.F m a ∧ (s.F m a = s.F m b ↔ m = s.tag k) := by
  let j := k-s.n
  have u : (j:ℝ)=(k:ℝ)-s.n := by unfold j;rw [Nat.cast_sub lo]
  have v : bit (j+1) ≠ s.tag k := by
    unfold tag bit j
    simp only [ne_eq,decide_eq_decide];omega
  have g : b ≤ s.L := r.trans ((s.inc.monotone hi).trans_eq s.last)
  have t : s.A ≤ a := by
    rw [← u] at l
    exact (le_add_of_nonneg_right (mul_nonneg (mul_pos s.cp s.pp).le
      (Nat.cast_nonneg j))).trans l
  have w : s.reverse a ≤ s.A := by
    rcases t.eq_or_lt with e|e
    · rw [← e,s.atA];exact s.sep.le
    · exact (s.desc e).le.trans (s.atA.le.trans s.sep.le)
  have z : 0 ≤ s.reverse b := by
    rw [s.high (t.trans o.le)]
    exact mul_nonneg s.cp.le (sub_nonneg.mpr g)
  have start := s.startCell m z (s.desc o).le w
  rw [show s.reverse a-s.reverse b=s.c*(b-a) by rw [s.high t,s.high (t.trans o.le)];ring] at start
  rw [node,if_neg (by omega : ¬ k+1 ≤ s.n)] at r
  push_cast at r
  have two := s.outerCell m (k:=j) (by unfold j;omega) (a:=a)
    (by rw [u];exact l) o.le (by rw [u];linarith only [r])
  have e : (m ≠ bit (j+1)) ↔ m=s.tag k := by
    cases m <;> cases ht : s.tag k <;> cases hb : bit (j+1) <;> simp_all only [ne_eq,not_true_eq_false] <;> decide
  simpa only [e] using s.lastRatio m o start (bit (j+1)) two

end
end Diode.Bands.Pattern

