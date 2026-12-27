import Debits

/-! The two directions pay for all missed markers, with no double counting. -/
namespace Diode.Bands.Pattern
noncomputable section
variable (s : Pattern) {x X y Y : ℝ}

def amount (m : Bool) (x y X Y : ℝ) := s.front m X-s.front m x+
  (if Y ≤ y then s.back m y-s.back m Y else 0)

private theorem span {a b : ℝ} (l : 0 ≤ a) (o : a ≤ b) (r : b ≤ s.table.L) :
    s.upper b-s.upper a ≤ s.amp^2*(s.lower b-s.lower a) := by
  rcases o.eq_or_lt with t|t
  · rw [t];simp
  apply Table.splitX (d:=s.table) (P:=fun u v =>
    s.upper v-s.upper u ≤ s.amp^2*(s.lower v-s.lower u)) l t r
  · intro i j k _ _ p q;linarith only [p,q]
  intro i hi u v _ o _ lo up
  have top : s.upper v-s.upper u=(if i=0 then 1 else s.amp)*(v-u) :=
    linear s.table.ordered (fun i => if i=0 then 1 else s.amp) hi
      lo (o.le.trans up) (lo.trans o.le) up
  have low : s.lower v-s.lower u=(if i=0 then 1 else 1/s.amp)*(v-u) :=
    linear s.table.ordered (fun i => if i=0 then 1 else 1/s.amp) hi
      lo (o.le.trans up) (lo.trans o.le) up
  rw [top,low,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr o.le)
  split
  · rw [mul_one];exact (one_lt_pow₀ s.contrast (by decide : (2:ℕ)≠0)).le
  have p := s.ap
  exact le_of_eq (by field_simp;ring)

private theorem reverseSquare {P Q B : ℝ}
    (l : B ≤ Q) (h : Q ≤ s.amp^2*B) :
    P*(2*s.R*((Q-B)/(s.amp+1))) ≤ (P-s.R*B)^2+s.R^2*(B*(Q-B)) := by
  let z := (Q-B)/(s.amp+1)
  have p : 0 < s.amp+1 := add_pos s.ap zero_lt_one
  have eq : z*(s.amp+1)=Q-B := div_mul_cancel₀ _ p.ne'
  have a : 0 ≤ z := div_nonneg (sub_nonneg.mpr l) p.le
  have b : z ≤ B*(s.amp-1) := (div_le_iff₀ p).mpr (by linarith only [h])
  have g := mul_le_mul_of_nonneg_left b a
  have e : B*(z*(s.amp+1))=B*(Q-B) := congrArg (fun w => B*w) eq
  have gap : z^2 ≤ B*(Q-B)-2*B*z := by rw [← e];linarith only [g]
  have r := mul_le_mul_of_nonneg_left gap (sq_nonneg s.R)
  have q := sq_nonneg (P-s.R*(B+z))
  change P*(2*s.R*z) ≤ _
  linarith only [r,q]

theorem coverCost (m : Bool) (x X : ℝ)
    (c : 0 ≤ y) (d : y ≤ s.table.L) (e : 0 ≤ Y) (f : Y ≤ s.table.L) :
    (s.table.K m X-s.table.K m x)*s.amount m x y X Y ≤ s.loss m x y X Y := by
  unfold amount front loss
  split
  next t =>
    have w := s.controls m e t d
    have g := s.reverseSquare (P:=s.table.K m X-s.table.K m x)
      w.2 (w.1.trans (s.span e t d))
    unfold back
    rw [← mul_sub,← sub_div,show s.table.K m y-s.lower y-(s.table.K m Y-s.lower Y)=
      s.table.K m y-s.table.K m Y-(s.lower y-s.lower Y) by ring]
    linarith only [g]
  have z := mul_nonneg (sq_nonneg s.R) (s.baseProduct m c d e f)
  have q := sq_nonneg (s.table.K m X-s.table.K m x+s.R*(s.lower Y-s.lower y))
  linarith only [z,q]

theorem scoreCast (x y : ℝ) : (s.score x y:ℝ)=s.index x+(s.n:ℝ)-s.index y := by
  have t : s.index y ≤ s.index x+s.n := (s.idx y).1.trans (Nat.le_add_left _ _)
  rw [score,Nat.cast_sub t,Nat.cast_add]

theorem multi (m : Bool) (a : 0 ≤ x) (o : x ≤ X) (b : X ≤ s.table.L)
    (d : y ≤ s.table.L) (e : 0 ≤ Y)
    (l : ¬(s.A ≤ x ∧ s.A ≤ y)) (r : ¬(s.A ≤ X ∧ s.A ≤ Y)) :
    s.per*((s.score X Y:ℝ)-s.score x y-1) ≤ s.amount m x y X Y := by
  rw [s.scoreCast,s.scoreCast]
  have h := s.frontPays m
  have g := s.backPays m
  have p := h.ordinary a o b
  unfold amount
  rcases le_or_gt (s.index y) (s.index Y) with q|q
  · have t := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr q) s.perPos.le
    split
    next u => linarith only [p,t,g.1 e u d]
    linarith only [p,t]
  have yhigh := (s.idx y).2.1 (s.index Y) q
  have u := ((s.idx Y).2.2 _ le_rfl (q.trans_le (s.idx y).1)).le.trans yhigh
  rw [if_pos u]
  have w := g.ordinary e u d
  rcases le_or_gt (s.index X) (s.index x) with k|k
  · have t := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr k) s.perPos.le
    linarith only [w,t,h.1 a o b]
  have H := (s.idx X).2.1 0 (by omega)
  have T := (s.idx y).2.1 0 (by omega)
  have small : x ≤ s.A := le_of_not_gt (fun v => l ⟨v.le,(s.midHi 0).le.trans T⟩)
  have low : Y ≤ s.A := le_of_not_gt (fun v => r ⟨(s.midHi 0).le.trans H,v.le⟩)
  by_cases z : m=bit 1
  · linarith only [w,h.extra a small H b (iff_true_intro z)]
  linarith only [p,g.extra e low T d (iff_false_intro z)]

end
end Diode.Bands.Pattern

