import PulseThermal.Calculus

/-! The sign test behind the duty-cycle transition. N is twice a Taylor
remainder. H has a fourth derivative with a single affine sign factor. -/

noncomputable section
open Set
namespace PulseThermal.Shape

def A (d : ℝ) := 2 * (2 - d) * (1 - d) * d
def N (d x : ℝ) :=
  2 * (x ^ (2 - d) - 1 - (2 - d) * (x - 1)) - (2 - d) * (1 - d) * (x - 1)^2
def N1 (d x : ℝ) := 2 * (2 - d) * (x ^ (1 - d) - 1 - (1 - d) * (x - 1))
def N2 (d x : ℝ) := 2 * (2 - d) * (1 - d) * (x ^ (-d) - 1)
def N3 (d x : ℝ) := -A d * x ^ (-d - 1)
def N4 (d x : ℝ) := A d * (d + 1) * x ^ (-d - 2)
def N5 (d x : ℝ) := -(A d * (d + 1) * (d + 2)) * x ^ (-d - 3)

theorem A_pos {d : ℝ} (hd : d ∈ OpenUnit) : 0 < A d := by
  unfold A
  have h := hd.1
  have k := sub_pos.mpr hd.2
  have j : 0 < 2 - d := by linarith
  positivity

theorem dN (d x : ℝ) (h : 0 < x) : HasDerivAt (N d) (N1 d x) x := by
  have r := Real.hasDerivAt_rpow_const (p := 2 - d) (Or.inl h.ne')
  have t := (hasDerivAt_id' x).sub_const 1
  convert ((((r.sub_const 1).sub (t.const_mul (2 - d))).const_mul 2).sub
    ((t.pow 2).const_mul ((2 - d) * (1 - d)))) using 1
  simp only [N1, show 2 - d - 1 = 1 - d by ring, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem dN1 (d x : ℝ) (h : 0 < x) : HasDerivAt (N1 d) (N2 d x) x := by
  have r := Real.hasDerivAt_rpow_const (p := 1 - d) (Or.inl h.ne')
  have t := (hasDerivAt_id' x).sub_const 1
  convert (((r.sub_const 1).sub (t.const_mul (1 - d))).const_mul (2 * (2 - d))) using 1
  rw [show 1 - d - 1 = -d by ring]
  unfold N2
  ring

theorem dN2 (d x : ℝ) (h : 0 < x) : HasDerivAt (N2 d) (N3 d x) x := by
  have r := Real.hasDerivAt_rpow_const (p := -d) (Or.inl h.ne')
  convert ((r.sub_const 1).const_mul (2 * (2 - d) * (1 - d))) using 1
  unfold N3 A
  ring

theorem dN3 (d x : ℝ) (h : 0 < x) : HasDerivAt (N3 d) (N4 d x) x := by
  have r := Real.hasDerivAt_rpow_const (p := -d - 1) (Or.inl h.ne')
  convert (r.const_mul (-A d)) using 1
  rw [show -d - 1 - 1 = -d - 2 by ring]
  unfold N4
  ring

theorem dN4 (d x : ℝ) (h : 0 < x) : HasDerivAt (N4 d) (N5 d x) x := by
  have r := Real.hasDerivAt_rpow_const (p := -d - 2) (Or.inl h.ne')
  convert (r.const_mul (A d * (d + 1))) using 1
  rw [show -d - 2 - 1 = -d - 3 by ring]
  unfold N5
  ring

theorem N_pos {d x : ℝ} (hd : d ∈ OpenUnit) (hx : x ∈ OpenUnit) : 0 < N d x := by
  refine (rightJet_of_deriv (dN d)).pos_of_neg (by simp [N]) (fun y hy => ?_) hx
  refine (rightJet_of_deriv (dN1 d)).neg_of_pos (by simp [N1]) (fun z hz => ?_) hy
  refine (rightJet_of_deriv (dN2 d)).pos_of_neg (by simp [N2]) (fun u hu => ?_) hz
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (A_pos hd)) (Real.rpow_pos_of_pos hu.1 _)

def J (d x : ℝ) := (1 - x) * N1 d x + 3 * N d x
def J1 (d x : ℝ) := (1 - x) * N2 d x + 2 * N1 d x
def J2 (d x : ℝ) := (1 - x) * N3 d x + N2 d x
def J3 (d x : ℝ) := (1 - x) * N4 d x
def J4 (d x : ℝ) := (1 - x) * N5 d x - N4 d x

theorem dJ (d x : ℝ) (h : 0 < x) : HasDerivAt (J d) (J1 d x) x := by
  convert ((((hasDerivAt_id' x).const_sub 1).mul (dN1 d x h)).add
    ((dN d x h).const_mul 3)) using 1
  unfold J1
  ring

theorem dJ1 (d x : ℝ) (h : 0 < x) : HasDerivAt (J1 d) (J2 d x) x := by
  convert ((((hasDerivAt_id' x).const_sub 1).mul (dN2 d x h)).add
    ((dN1 d x h).const_mul 2)) using 1
  unfold J2
  ring

theorem dJ2 (d x : ℝ) (h : 0 < x) : HasDerivAt (J2 d) (J3 d x) x := by
  convert ((((hasDerivAt_id' x).const_sub 1).mul (dN3 d x h)).add (dN2 d x h)) using 1
  unfold J3
  ring

theorem dJ3 (d x : ℝ) (h : 0 < x) : HasDerivAt (J3 d) (J4 d x) x := by
  convert (((hasDerivAt_id' x).const_sub 1).mul (dN4 d x h)) using 1
  unfold J4
  ring

def H (p d x : ℝ) := x * J d x + (d - p) * ((1 - x) * N d x)
def H1 (p d x : ℝ) := J d x + x * J1 d x + (d - p) * ((1 - x) * N1 d x - N d x)
def H2 (p d x : ℝ) := 2 * J1 d x + x * J2 d x + (d - p) * ((1 - x) * N2 d x - 2 * N1 d x)
def H3 (p d x : ℝ) := 3 * J2 d x + x * J3 d x + (d - p) * ((1 - x) * N3 d x - 3 * N2 d x)
def line (p d x : ℝ) := (d + 1) * (2 - p) * (1 - x) + (3 * d - 1 - 4 * p) * x
def H4 (p d x : ℝ) := A d * x ^ (-d - 2) * line p d x

theorem dH (p d x : ℝ) (h : 0 < x) : HasDerivAt (H p d) (H1 p d x) x := by
  have i := hasDerivAt_id' x
  convert ((i.mul (dJ d x h)).add (((i.const_sub 1).mul (dN d x h)).const_mul (d - p))) using 1
  unfold H1
  ring

theorem dH1 (p d x : ℝ) (h : 0 < x) : HasDerivAt (H1 p d) (H2 p d x) x := by
  have i := hasDerivAt_id' x
  convert (((dJ d x h).add (i.mul (dJ1 d x h))).add
    ((((i.const_sub 1).mul (dN1 d x h)).sub (dN d x h)).const_mul (d - p))) using 1
  unfold H2
  ring

theorem dH2 (p d x : ℝ) (h : 0 < x) : HasDerivAt (H2 p d) (H3 p d x) x := by
  have i := hasDerivAt_id' x
  convert ((((dJ1 d x h).const_mul 2).add (i.mul (dJ2 d x h))).add
    ((((i.const_sub 1).mul (dN2 d x h)).sub ((dN1 d x h).const_mul 2)).const_mul (d - p))) using 1
  unfold H3
  ring

theorem dH3 (p d x : ℝ) (h : 0 < x) : HasDerivAt (H3 p d) (H4 p d x) x := by
  have i := hasDerivAt_id' x
  convert ((((dJ2 d x h).const_mul 3).add (i.mul (dJ3 d x h))).add
    ((((i.const_sub 1).mul (dN3 d x h)).sub ((dN2 d x h).const_mul 3)).const_mul (d - p))) using 1
  unfold H4 J3 J4 N3 N4 N5 line
  rw [show -d - 3 = -d - 2 - 1 by ring, Real.rpow_sub_one h.ne',
    show -d - 1 = -d - 2 + 1 by ring, Real.rpow_add_one h.ne']
  field_simp
  ring

@[simp] theorem H_one (p d : ℝ) : H p d 1 = 0 := by simp [H, J, N]
@[simp] theorem H1_one (p d : ℝ) : H1 p d 1 = 0 := by simp [H1, J, J1, N, N1]
@[simp] theorem H2_one (p d : ℝ) : H2 p d 1 = 0 := by simp [H2, J1, J2, N1, N2]
@[simp] theorem H3_one (p d : ℝ) : H3 p d 1 = 0 := by simp [H3, J2, J3, N2]

theorem H_zero (p : ℝ) {d : ℝ} (hd : d ∈ OpenUnit) : H p d 0 = (d - p) * (d * (1 - d)) := by
  have h : 2 - d ≠ 0 := by linarith [hd.2]
  simp only [H, N, Real.zero_rpow h]
  ring

theorem H_cont (p : ℝ) {d : ℝ} (hd : d ∈ OpenUnit) : Continuous (H p d) := by
  have hn : Continuous (N d) := by
    have hr := Real.continuous_rpow_const (q := 2 - d) (by linarith [hd.2])
    unfold N
    exact (continuous_const.mul ((hr.sub continuous_const).sub
      (continuous_const.mul (continuous_id'.sub continuous_const)))).sub
      (continuous_const.mul ((continuous_id'.sub continuous_const).pow 2))
  have hn1 : Continuous (N1 d) := by
    have hr := Real.continuous_rpow_const (q := 1 - d) (by linarith [hd.2])
    exact continuous_const.mul ((hr.sub continuous_const).sub
      (continuous_const.mul (continuous_id'.sub continuous_const)))
  have hj : Continuous (J d) :=
    ((continuous_const.sub continuous_id').mul hn1).add (continuous_const.mul hn)
  exact (continuous_id'.mul hj).add (continuous_const.mul ((continuous_const.sub continuous_id').mul hn))

theorem H4_down {p d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) : Down (H4 p d) := by
  intro x y hx hy hxy h1 h2
  have pos (z : ℝ) (hz : z ∈ OpenUnit) : 0 < A d * z ^ (-d - 2) :=
    mul_pos (A_pos hd) (Real.rpow_pos_of_pos hz.1 _)
  have hl : line p d x ≤ 0 := le_of_not_gt fun h => not_lt_of_ge h1 (mul_pos (pos x hx) h)
  have hr : 0 ≤ line p d y := le_of_not_gt fun h =>
    not_lt_of_ge h2 (mul_neg_of_pos_of_neg (pos y hy) h)
  have hs : line p d y - line p d x = -((3 - d) * (1 + p)) * (y - x) := by
    unfold line
    ring
  have hm : 0 < (3 - d) * (1 + p) :=
    mul_pos (by linarith [hd.2]) (by linarith [hp.1])
  linarith [mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (sub_pos.mpr hxy)]

theorem H1_up {p d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) : Up (H1 p d) :=
  (rightJet_of_deriv (dH1 p d)).up (H1_one p d)
    ((rightJet_of_deriv (dH2 p d)).down (H2_one p d)
      ((rightJet_of_deriv (dH3 p d)).up (H3_one p d) (H4_down hp hd)))

theorem H_down {p d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) : Down (H p d) :=
  (rightJet_of_deriv (dH p d)).down (H_one p d) (H1_up hp hd)

theorem H_neg {p d x : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (h : d ≤ p) (hx : x ∈ OpenUnit) : H p d x < 0 := by
  have h0 : H p d 0 ≤ 0 := by
    rw [H_zero p hd]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (mul_nonneg hd.1.le (sub_nonneg.mpr hd.2.le))
  exact lt_of_not_ge (down_from_left (rightJet_of_deriv (dH p d)) (H_one p d) (H1_up hp hd)
    le_rfl hx hx.1 (H_cont p hd).continuousOn h0)

theorem H_pos {p d x : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (h : 1 + 4 * p ≤ 3 * d) (hx : x ∈ OpenUnit) : 0 < H p d x := by
  refine (rightJet_of_deriv (dH p d)).pos_of_neg (H_one p d) (fun y hy => ?_) hx
  refine (rightJet_of_deriv (dH1 p d)).neg_of_pos (H1_one p d) (fun z hz => ?_) hy
  refine (rightJet_of_deriv (dH2 p d)).pos_of_neg (H2_one p d) (fun u hu => ?_) hz
  refine (rightJet_of_deriv (dH3 p d)).neg_of_pos (H3_one p d) (fun v hv => ?_) hu
  apply mul_pos (mul_pos (A_pos hd) (Real.rpow_pos_of_pos hv.1 _))
  exact add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos (by linarith [hd.1]) (by linarith [hp.2])) (sub_pos.mpr hv.2))
    (mul_nonneg (by linarith) hv.1.le)

end PulseThermal.Shape
