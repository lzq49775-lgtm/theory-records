import Summed

/-! The cumulative deficit penalty is the minimum of a linear term in
the shortage and an energy bound for two simultaneously high states. -/
namespace Diode.Bands.Pattern
noncomputable section
variable (s : Pattern) {x X y Y : ℝ} {i j : ℕ}

def fee (k : ℕ) := min (s.H^2/s.A) (s.per*(k:ℝ))
def cap (k : ℕ) := s.R*s.M/(s.M+s.fee k)
def deficit (i : ℕ) (x y : ℝ) := s.per*((s.score x y:ℝ)-i)
def phi (i : ℕ) (x y : ℝ) :=
  min (s.H^2/s.A) (max (s.barrier x y) (max 0 (s.deficit i x y)))

theorem feeNN (k : ℕ) : 0 ≤ s.fee k := le_min (div_nonneg (sq_nonneg _) s.Ap.le)
  (mul_nonneg s.perPos.le (Nat.cast_nonneg _))

theorem phiNN (i : ℕ) (x y : ℝ) : 0 ≤ s.phi i x y :=
  le_min (div_nonneg (sq_nonneg _) s.Ap.le) ((le_max_left _ _).trans (le_max_right _ _))

theorem startPhi (i : ℕ) : s.phi i 0 s.table.L=0 := by
  have t : s.per*((s.score 0 s.table.L:ℝ)-i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos s.perPos.le (by simp [s.scoreZero])
  rw [phi,deficit,max_eq_left t]
  simp [barrier,min_eq_right (div_nonneg (sq_nonneg s.H) s.Ap.le)]

theorem endPhi {k : ℕ} (h : i+k ≤ 2*s.n) : s.fee k ≤ s.phi i s.table.L 0 := by
  unfold fee phi deficit
  rw [s.scoreEnd]
  apply min_le_min le_rfl
  apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
  apply mul_le_mul_of_nonneg_left _ s.perPos.le
  have q : (i:ℝ)+k ≤ ((2*s.n:ℕ):ℝ) := by exact_mod_cast h
  linarith

theorem thresholdBarrier (l : s.A ≤ x) (r : s.A ≤ y) : s.H^2/s.A ≤ s.barrier x y := by
  have a : s.upper s.A-s.upper 0=s.A := s.centreProfile _ _
  have b : s.lower s.A-s.lower 0=s.A := s.centreProfile _ _
  have t : 0 ≤ 2*s.rate-s.rate^2 := by
    linarith only [mul_nonneg s.rp.le (sub_nonneg.mpr s.rle),s.rp]
  have p := mul_le_mul_of_nonneg_left (s.upper.monotone l) t
  have q := mul_le_mul_of_nonneg_left (s.lower.monotone r) (mul_pos (mul_pos
    (by norm_num : (0:ℝ)<2) s.rp) s.pos).le
  have drop : s.R*(s.lower s.table.L-s.lower s.A)=s.A-s.H := by
    have e : s.M=s.A+s.amp*(s.c*s.X) := s.Mform
    have d := s.meet
    unfold H amp at *
    linarith only [d,e,congrArg (fun z => s.R*z) b]
  have value : s.barrier s.A s.A=s.H^2/s.A := by
    unfold barrier
    rw [a,show s.lower s.A-s.lower s.table.L= -(s.lower s.table.L-s.lower s.A) by ring,
      mul_neg,mul_assoc (2*s.rate) s.R _,drop]
    unfold rate
    have h := s.Ap
    field_simp;ring
  rw [← value]
  unfold barrier
  linarith only [p,q]


theorem penalise (m : Bool) (count : i < j)
    (a : 0 ≤ x) (o : x ≤ X) (b : X ≤ s.table.L) (c : 0 ≤ y) (d : y ≤ s.table.L)
    (e : 0 ≤ Y) (f : Y ≤ s.table.L) :
    (s.table.K m X-s.table.K m x)*(s.phi j X Y-s.phi i x y) ≤
      s.loss m x y X Y := by
  have pos := sub_nonneg.mpr ((s.table.strict m).monotone o)
  have z : 0 ≤ s.loss m x y X Y := by
    simpa using s.lossSquare m 0 a o b c d e f
  rcases le_or_gt (s.phi j X Y) (s.phi i x y) with no|go
  · exact (mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr no)).trans z
  have top : s.phi j X Y ≤ s.H^2/s.A := min_le_left _ _
  have less := go.trans_le top
  have leftEq : s.phi i x y=max (s.barrier x y) (max 0 (s.deficit i x y)) := by
    unfold phi at less ⊢
    rcases le_total (max (s.barrier x y) (max 0 (s.deficit i x y))) (s.H^2/s.A) with q|q
    · exact min_eq_right q
    rw [min_eq_left q] at less
    exact (lt_irrefl _ less).elim
  have first : s.barrier x y ≤ s.phi i x y := leftEq.symm ▸ le_max_left _ _
  have prev : s.deficit i x y ≤ s.phi i x y := by
    rw [leftEq];exact (le_max_right _ _).trans (le_max_right _ _)
  rcases le_or_gt (s.phi j X Y) (s.barrier X Y) with ok|bad
  · have step : (s.table.K m X-s.table.K m x)*(s.barrier X Y-s.barrier x y) ≤
        s.loss m x y X Y := by
      unfold barrier
      linarith only [s.lossSquare m s.rate a o b c d e f]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub ok first) pos).trans step
  have high := (s.phiNN i x y).trans_lt go
  have last : s.phi j X Y ≤ s.deficit j X Y := by
    by_contra h
    have w : s.phi j X Y ≤ max (s.barrier X Y) (max 0 (s.deficit j X Y)) := min_le_right _ _
    exact (not_lt.mpr w) (max_lt bad (max_lt high (lt_of_not_ge h)))
  have left : ¬(s.A ≤ x ∧ s.A ≤ y) :=
    fun q => (not_le.mpr less) ((s.thresholdBarrier q.1 q.2).trans first)
  have right : ¬(s.A ≤ X ∧ s.A ≤ Y) :=
    fun q => (not_le.mpr bad) (top.trans (s.thresholdBarrier q.1 q.2))
  have inc : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  have sub : s.deficit j X Y-s.deficit i x y ≤ s.amount m x y X Y := by
    apply le_trans _ (s.multi m a o b d e left right)
    rw [deficit,deficit,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ s.perPos.le
    linarith only [inc]
  exact (mul_le_mul_of_nonneg_left ((sub_le_sub last prev).trans sub) pos).trans
    (s.coverCost m x X c d e f)

end
end Diode.Bands.Pattern
