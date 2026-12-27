import Loss

/-! A capped test potential with a correction when the temperature
milestones outnumber the available rods. -/
namespace Diode.Bands.Pattern
noncomputable section
variable (s : Pattern) {x X y Y : ℝ} {i j : ℕ}

def H := s.R*(s.A-s.c^2*s.X)
def rate := s.H/s.A
def charge := min (s.H^2/s.A) (min s.miss (2*s.R*s.leanDrop))
def limit := s.R*s.M/(s.M+s.charge)

theorem Hpos : 0 < s.H := mul_pos s.pos (sub_pos.mpr s.sep)
theorem Hle : s.H ≤ s.A := by
  have t := mul_pos s.pp s.np
  unfold H Pattern.X A p at *
  linarith only [t]
theorem rp : 0 < s.rate := div_pos s.Hpos s.Ap
theorem rle : s.rate ≤ 1 := (div_le_one s.Ap).mpr s.Hle
theorem rateH : s.rate*s.A=s.H := div_mul_cancel₀ _ s.Ap.ne'
theorem pay : 0 < s.charge := lt_min (div_pos (sq_pos_of_pos s.Hpos) s.Ap)
  (lt_min s.missPos (mul_pos (mul_pos (by norm_num) s.pos) s.dropPos))
theorem below : s.limit < s.R := by
  unfold limit
  apply (div_lt_iff₀ (add_pos s.Mp s.pay)).mpr
  linarith only [mul_pos s.pos s.pay]

def barrier (x y : ℝ) :=
  (2*s.rate-s.rate^2)*(s.upper x-s.upper 0)+2*s.rate*s.R*(s.lower y-s.lower s.table.L)

theorem highBarrier (l : s.A ≤ x) (r : s.A ≤ y) : s.charge ≤ s.barrier x y := by
  have a : s.upper s.A-s.upper 0=s.A := s.centreProfile _ _
  have b : s.lower s.A-s.lower 0=s.A := s.centreProfile _ _
  have t : 0 ≤ 2*s.rate-s.rate^2 := by
    linarith only [mul_nonneg s.rp.le (sub_nonneg.mpr s.rle),s.rp]
  have p := mul_le_mul_of_nonneg_left (s.upper.monotone l) t
  have q := mul_le_mul_of_nonneg_left (s.lower.monotone r) (mul_pos (mul_pos
    (by norm_num : (0:ℝ)<2) s.rp) s.pos).le
  have cap : s.charge ≤ s.H^2/s.A := min_le_left _ _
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
  apply cap.trans
  rw [← value]
  unfold barrier
  linarith only [p,q]

def potential (i : ℕ) (x y : ℝ) :=
  if i < s.score x y then s.charge else min s.charge (max 0 (s.barrier x y))

theorem range (i : ℕ) (x y : ℝ) : 0 ≤ s.potential i x y ∧ s.potential i x y ≤ s.charge := by
  unfold potential
  split
  · exact ⟨s.pay.le,le_rfl⟩
  exact ⟨le_min s.pay.le (le_max_left _ _),min_le_left _ _⟩

theorem initial (i : ℕ) : s.potential i 0 s.table.L=0 := by
  simp [potential,s.scoreZero,barrier,min_eq_right s.pay.le]

theorem terminal (h : i < 2*s.n) : s.potential i s.table.L 0=s.charge := by
  rw [potential,s.scoreEnd,if_pos h]

theorem corrected (m : Bool) (count : i < j)
    (a : 0 ≤ x) (o : x ≤ X) (b : X ≤ s.table.L) (c : 0 ≤ y) (d : y ≤ s.table.L)
    (e : 0 ≤ Y) (f : Y ≤ s.table.L) :
    (s.table.K m X-s.table.K m x)*(s.potential j X Y-s.potential i x y) ≤
      s.loss m x y X Y := by
  have pos := sub_nonneg.mpr ((s.table.strict m).monotone o)
  have z : 0 ≤ s.loss m x y X Y := by
    simpa using s.lossSquare m 0 a o b c d e f
  have g := s.range i x y
  have h := s.range j X Y
  have total : s.potential j X Y-s.potential i x y ≤ s.charge := by linarith only [h.2,g.1]
  rcases le_or_gt (s.potential j X Y) (s.potential i x y) with no|go
  · exact (mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr no)).trans z
  have less := go.trans_le h.2
  have one : s.score x y ≤ i ∧ s.barrier x y ≤ s.potential i x y := by
    unfold potential at less ⊢
    by_cases inc : i < s.score x y
    · rw [if_pos inc] at less
      exact (lt_irrefl _ less).elim
    rw [if_neg inc] at less ⊢
    rcases le_total (max 0 (s.barrier x y)) s.charge with q|q
    · rw [min_eq_right q]
      exact ⟨by omega,le_max_right _ _⟩
    rw [min_eq_left q] at less
    exact (lt_irrefl _ less).elim
  have step : (s.table.K m X-s.table.K m x)*(s.barrier X Y-s.barrier x y) ≤
      s.loss m x y X Y := by
    unfold barrier
    linarith only [s.lossSquare m s.rate a o b c d e f]
  rcases le_or_gt (s.potential j X Y) (s.barrier X Y) with ok|bad
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub ok one.2) pos).trans step
  have two : j < s.score X Y := by
    by_cases no : j < s.score X Y
    · exact no
    exfalso
    have u := g.1.trans_lt go
    unfold potential at bad u
    rw [if_neg no] at bad u
    rcases le_total 0 (s.barrier X Y) with r|r
    · rw [max_eq_right r] at bad
      exact (not_le.mpr bad) (min_le_right _ _)
    rw [max_eq_left r] at u
    exact (not_le.mpr u) (min_le_right _ _)
  have left : ¬ (s.A ≤ x ∧ s.A ≤ y) :=
    fun w => (not_le.mpr less) ((s.highBarrier w.1 w.2).trans one.2)
  have right : ¬ (s.A ≤ X ∧ s.A ≤ Y) :=
    fun w => (not_le.mpr bad) (h.2.trans (s.highBarrier w.1 w.2))
  rcases s.missed m left right (by omega) with q|q
  · have p : s.charge ≤ s.miss := (min_le_right _ _).trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left (total.trans p) pos).trans (s.costF q a o b c d e f)
  have p : s.charge ≤ 2*s.R*s.leanDrop := (min_le_right _ _).trans (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_left (total.trans p) pos).trans (s.costR q a o b d e)

end
end Diode.Bands.Pattern

