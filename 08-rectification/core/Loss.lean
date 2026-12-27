import Milestones

/-! Local losses under wrong material assignments on a half-band. -/
namespace Diode.Bands.Pattern
noncomputable section
variable (s : Pattern) {x X y Y : ℝ} {j : ℕ} {m : Bool}

def upper := s.profile s.amp s.ap
def lower := s.profile (1/s.amp) (one_div_pos.mpr s.ap)
def M := s.upper s.table.L-s.upper 0
def miss := (s.amp-1/s.amp)*s.half
def leanDrop := (1-1/s.amp)*s.half

theorem Mp : 0 < s.M := sub_pos.mpr (s.upper.strictMono s.table.Lpos)
theorem Mform : s.M = s.A+s.amp*(s.c*s.X) := s.mass _ _
theorem meet : s.M = s.R*(s.lower s.table.L-s.lower 0) := s.envelope.total

theorem missPos : 0 < s.miss := mul_pos (sub_pos.mpr
  ((div_lt_iff₀ s.ap).mpr (one_lt_mul_of_lt_of_le s.contrast s.contrast.le))) s.half_pos

theorem dropPos : 0 < s.leanDrop :=
  mul_pos (sub_pos.mpr ((div_lt_iff₀ s.ap).mpr (by simpa using s.contrast))) s.half_pos

theorem controls (m : Bool) (hx : 0 ≤ x) (o : x ≤ X) (hX : X ≤ s.table.L) :
    s.table.K m X-s.table.K m x ≤ s.upper X-s.upper x ∧
    s.lower X-s.lower x ≤ s.table.K m X-s.table.K m x := by
  have w := s.bracket m hx o hX
  rwa [one_mul] at w

theorem centreProfile (t : ℝ) (h : 0 < t) : s.profile t h s.A-s.profile t h 0=s.A := by
  have w := linear s.table.ordered (fun i => if i=0 then 1 else t) (i:=0)
    s.table.pos s.table.zero.le (s.Ap.le.trans_eq s.atOne.symm)
    (s.table.zero.le.trans s.Ap.le) s.atOne.ge
  simp only [if_true,one_mul,sub_zero] at w
  exact w

theorem flank (t : ℝ) (h : 0 < t) (hj : j < s.n)
    (l : s.start j ≤ x) (r : x+s.half ≤ s.start (j+1)) :
    s.profile t h (x+s.half)-s.profile t h x=t*s.half := by
  have o : x ≤ x+s.half := le_add_of_nonneg_right s.half_pos.le
  have w := linear s.table.ordered (fun i => if i=0 then 1 else t) (i:=j+1)
    (Nat.succ_lt_succ hj) l (o.trans r) (l.trans o) r
  simp only [Nat.succ_ne_zero,if_false,add_sub_cancel_left] at w
  exact w

theorem flankLaw (m : Bool) (hj : j < s.n)
    (l : s.start j ≤ x) (r : x+s.half ≤ s.start (j+1)) :
    s.table.K m (x+s.half)-s.table.K m x =
      (if m=bit (j+1) then 1/s.amp else s.amp)*s.half := by
  have o : x ≤ x+s.half := le_add_of_nonneg_right s.half_pos.le
  have w := s.table.cell m (i:=j+1) (Nat.succ_lt_succ hj) l (o.trans r) (l.trans o) r
  rw [add_sub_cancel_left] at w
  exact w

theorem wrongF (em : s.portion m x X True) (hx : 0 ≤ x) (hX : X ≤ s.table.L) :
    s.miss ≤ s.upper X-s.upper x-(s.table.K m X-s.table.K m x) := by
  obtain ⟨k,hk,t,l,r,a,b,e⟩ := em
  have o : t ≤ t+s.half := le_add_of_nonneg_right s.half_pos.le
  have h := s.flankLaw m hk a b
  rw [if_pos (e.mpr trivial)] at h
  have g : s.upper (t+s.half)-s.upper t=s.amp*s.half := s.flank _ _ hk a b
  have p := (s.controls m hx l (o.trans (r.trans hX))).1
  have q := (s.controls m ((hx.trans l).trans o) r hX).1
  unfold miss;linarith only [h,g,p,q]

theorem wrongR (em : s.portion m Y y False) (hy : 0 ≤ Y) (hY : y ≤ s.table.L) :
    (1/s.amp)*s.half ≤ s.lower y-s.lower Y ∧
    s.miss ≤ s.table.K m y-s.table.K m Y-(s.lower y-s.lower Y) := by
  obtain ⟨k,hk,t,l,r,a,b,e⟩ := em
  have o : t ≤ t+s.half := le_add_of_nonneg_right s.half_pos.le
  have h := s.flankLaw m hk a b
  rw [if_neg (show m≠bit (k+1) from e.mp)] at h
  have g : s.lower (t+s.half)-s.lower t=(1/s.amp)*s.half := s.flank _ _ hk a b
  have p := (s.controls m hy l (o.trans (r.trans hY))).2
  have q := (s.controls m ((hy.trans l).trans o) r hY).2
  constructor
  · linarith only [g,s.lower.monotone l,s.lower.monotone r]
  unfold miss;linarith only [h,g,p,q]

def loss (m : Bool) (x y X Y : ℝ) :=
  (s.table.K m X-s.table.K m x)*(s.upper X-s.upper x+2*s.R*(s.lower Y-s.lower y))+
  (s.table.K m Y-s.table.K m y)*(s.R^2*(s.lower Y-s.lower y))

theorem lossFlip (m : Bool) (x y X Y : ℝ) : s.loss m x y X Y=s.loss m X Y x y := by
  unfold loss;ring

theorem baseProduct (m : Bool) (a : 0 ≤ y) (b : y ≤ s.table.L)
    (c : 0 ≤ Y) (d : Y ≤ s.table.L) :
    0 ≤ (s.lower Y-s.lower y)*(s.table.K m Y-s.table.K m y-(s.lower Y-s.lower y)) := by
  rcases le_total y Y with o|o
  · exact mul_nonneg (sub_nonneg.mpr (s.lower.monotone o))
      (sub_nonneg.mpr (s.controls m a o d).2)
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (s.lower.monotone o))
    (by linarith only [(s.controls m c o b).2])

theorem lossSquare (m : Bool) (t : ℝ)
    (a : 0 ≤ x) (o : x ≤ X) (b : X ≤ s.table.L) (c : 0 ≤ y) (d : y ≤ s.table.L)
    (e : 0 ≤ Y) (f : Y ≤ s.table.L) :
    (s.table.K m X-s.table.K m x)*
      ((2*t-t^2)*(s.upper X-s.upper x)+2*t*s.R*(s.lower Y-s.lower y)) ≤ s.loss m x y X Y := by
  have z := mul_nonneg (sq_nonneg s.R) (s.baseProduct m c d e f)
  have h := mul_nonneg (sq_nonneg (1-t))
    (mul_nonneg (sub_nonneg.mpr ((s.table.strict m).monotone o))
      (sub_nonneg.mpr (s.controls m a o b).1))
  have q := sq_nonneg ((1-t)*(s.table.K m X-s.table.K m x)+s.R*(s.lower Y-s.lower y))
  unfold loss;linarith only [h,z,q]

theorem costF (w : s.portion m x X True)
    (a : 0 ≤ x) (o : x ≤ X) (b : X ≤ s.table.L) (c : 0 ≤ y) (d : y ≤ s.table.L)
    (e : 0 ≤ Y) (f : Y ≤ s.table.L) :
    (s.table.K m X-s.table.K m x)*s.miss ≤ s.loss m x y X Y := by
  have z := mul_nonneg (sq_nonneg s.R) (s.baseProduct m c d e f)
  have h := mul_le_mul_of_nonneg_left (s.wrongF w a b)
    (sub_nonneg.mpr ((s.table.strict m).monotone o))
  have q := sq_nonneg ((s.table.K m X-s.table.K m x)+s.R*(s.lower Y-s.lower y))
  unfold loss;linarith only [h,z,q]

private theorem gap (t : ℝ) (g : 1/s.amp*s.half ≤ t) :
    s.leanDrop^2 ≤ t*(s.miss-2*s.leanDrop) := by
  have a : s.miss-2*s.leanDrop=(s.amp-1)^2/s.amp*s.half := by
    unfold miss leanDrop
    have u := s.ap
    field_simp;ring
  have b : s.leanDrop^2=1/s.amp*s.half*(s.miss-2*s.leanDrop) := by
    rw [a];unfold leanDrop
    have u := s.ap
    field_simp;ring
  rw [b]
  exact mul_le_mul_of_nonneg_right g (by
    rw [a];exact mul_nonneg (div_nonneg (sq_nonneg _) s.ap.le) s.half_pos.le)

theorem costR (w : s.portion m Y y False)
    (a : 0 ≤ x) (o : x ≤ X) (b : X ≤ s.table.L) (d : y ≤ s.table.L) (e : 0 ≤ Y) :
    (s.table.K m X-s.table.K m x)*(2*s.R*s.leanDrop) ≤ s.loss m x y X Y := by
  obtain ⟨i,j⟩ := s.wrongR w e d
  have h := mul_nonneg (sub_nonneg.mpr ((s.table.strict m).monotone o))
    (sub_nonneg.mpr (s.controls m a o b).1)
  have r : 0 ≤ s.lower y-s.lower Y :=
    (mul_nonneg (one_div_pos.mpr s.ap).le s.half_pos.le).trans i
  have z := mul_le_mul_of_nonneg_left (s.gap _ i) (sq_nonneg s.R)
  have t := mul_le_mul_of_nonneg_left j (mul_nonneg (sq_nonneg s.R) r)
  have q := sq_nonneg ((s.table.K m X-s.table.K m x)-s.R*(s.lower y-s.lower Y+s.leanDrop))
  unfold loss;linarith only [h,q,z,t]

end
end Diode.Bands.Pattern

