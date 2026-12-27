import HalfBudget

/-! A stronger charge along each monotone branch. There is no square loss
in a chain, so both biased experiments pay the full primitive deficit. -/
namespace Diode.Bands.Pattern
noncomputable section
variable (s : Pattern) {x X y Y : ℝ}

private theorem paid (m : Bool) {F B : ℝ → ℝ} (h : s.Pays m True F) (g : s.Pays m False B)
    (a : 0 ≤ x) (o : x ≤ X) (b : X ≤ s.table.L) (d : y ≤ s.table.L) (e : 0 ≤ Y) (u : Y ≤ y)
    (l : ¬(s.A ≤ x ∧ s.A ≤ y)) (r : ¬(s.A ≤ X ∧ s.A ≤ Y)) :
    s.per*((s.score X Y:ℝ)-s.score x y-1) ≤ F X-F x+(B y-B Y) := by
  rw [s.scoreCast,s.scoreCast]
  have p := h.ordinary a o b
  have w := g.ordinary e u d
  rcases le_or_gt (s.index y) (s.index Y) with q|q
  · have t := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr q) s.perPos.le
    linarith only [p,t,g.1 e u d]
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

theorem tally (m : Bool)
    (a : 0 ≤ x) (o : x ≤ X) (b : X ≤ s.table.L) (d : y ≤ s.table.L) (e : 0 ≤ Y) (u : Y ≤ y)
    (l : ¬(s.A ≤ x ∧ s.A ≤ y)) (r : ¬(s.A ≤ X ∧ s.A ≤ Y)) :
    s.miss*((s.score X Y:ℝ)-s.score x y-1) ≤
      s.upper X-s.upper x-(s.table.K m X-s.table.K m x)+
        (s.table.K m y-s.table.K m Y-(s.lower y-s.lower Y)) := by
  let z := s.per/s.miss
  have p : 0 < z := div_pos s.perPos s.missPos
  have id : z*s.miss=s.per := div_mul_cancel₀ _ s.missPos.ne'
  let F := fun x => z*(s.upper x-s.table.K m x)
  let B := fun y => z*(s.table.K m y-s.lower y)
  have h : s.Pays m True F := by
    refine ⟨?_,?_⟩
    · intro v w left order right
      exact mul_le_mul_of_nonneg_left ((s.frontPays m).1 left order right) p.le
    intro v w left right seg
    have g := mul_le_mul_of_nonneg_left (s.wrongF seg left right) p.le
    rw [id] at g
    unfold F
    linarith only [g]
  have g : s.Pays m False B := by
    refine ⟨?_,?_⟩
    · intro v w left order right
      unfold B
      apply mul_le_mul_of_nonneg_left _ p.le
      linarith only [(s.controls m left order right).2]
    intro v w left right seg
    have q := mul_le_mul_of_nonneg_left (s.wrongR seg left right).2 p.le
    rw [id] at q
    unfold B
    linarith only [q]
  have t := s.paid m h g a o b d e u l r
  unfold F B at t
  rw [← id] at t
  apply le_of_mul_le_mul_left _ p
  linarith only [t]

def totalAt (T x y : ℝ) := s.upper x-s.upper 0+T*(s.lower y-s.lower 0)

theorem notHigh {T : ℝ} (t : 1 ≤ T) (large : s.M < (1+T)*s.A)
    (l : s.totalAt T x y ≤ s.M) : ¬(s.A ≤ x ∧ s.A ≤ y) := by
  intro h
  have a : s.upper s.A-s.upper 0=s.A := s.centreProfile _ _
  have b : s.lower s.A-s.lower 0=s.A := s.centreProfile _ _
  have w := mul_le_mul_of_nonneg_left (s.lower.monotone h.2) (zero_le_one.trans t)
  unfold totalAt at l
  linarith only [a,congrArg (fun v => T*v) b,s.upper.monotone h.1,w,l,large]

end
end Diode.Bands.Pattern

