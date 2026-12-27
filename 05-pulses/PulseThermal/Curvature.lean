import PulseThermal.Shape

/-! Curvature of the thermal kernel relative to the sample basis.
No assumption on moments or on the number of relaxation times occurs here. -/

noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal
open Shape

def slopeK (d x : ℝ) := (1 - x ^ d - d * x ^ (d - 1) * (1 - x)) / (1 - x)^2
def Q (p d x : ℝ) := x ^ (d - p) * N d x / (1 - x)^3
def Q1 (p d x : ℝ) := x ^ (d - p - 1) * H p d x / (1 - x)^4

theorem kernel_deriv (d : ℝ) {x : ℝ} (hx : x ∈ OpenUnit) :
    HasDerivAt (kernel d) (slopeK d x) x := by
  have i := (hasDerivAt_id' x).const_sub 1
  have r := Real.hasDerivAt_rpow_const (p := d) (Or.inl hx.1.ne')
  have h := (r.const_sub 1).div i (sub_ne_zero.mpr hx.2.ne')
  have h' : HasDerivAt (fun y : ℝ => (1 - y ^ d) / (1 - y)) (slopeK d x) x := by
    convert h using 1
    unfold slopeK
    ring
  exact h'.congr_of_eventuallyEq (by
    filter_upwards [gt_mem_nhds hx.2] with y hy
    exact kernel_formula d (ne_of_lt hy))

theorem slopeK_deriv (p d : ℝ) {x : ℝ} (hx : x ∈ OpenUnit) :
    HasDerivAt (slopeK d) (x ^ (p - 2) * Q p d x) x := by
  have i := (hasDerivAt_id' x).const_sub 1
  have r := Real.hasDerivAt_rpow_const (p := d) (Or.inl hx.1.ne')
  have r1 := Real.hasDerivAt_rpow_const (p := d - 1) (Or.inl hx.1.ne')
  have h0 := hx.1.ne'
  have h1 := sub_ne_zero.mpr hx.2.ne'
  have h2 := (Real.rpow_pos_of_pos hx.1 d).ne'
  convert (((r.const_sub 1).sub ((r1.const_mul d).mul i)).div (i.pow 2)
    (pow_ne_zero 2 h1)) using 1
  unfold Q N
  rw [← mul_div_assoc, ← mul_assoc, ← Real.rpow_add hx.1,
    show p - 2 + (d - p) = d - 2 by ring, Real.rpow_sub hx.1 d 2, Real.rpow_two,
    Real.rpow_sub hx.1 2 d, Real.rpow_two,
    Real.rpow_sub_one h0 (d - 1), Real.rpow_sub_one h0 d]
  norm_num
  field_simp
  ring

theorem Q_deriv (p d : ℝ) {x : ℝ} (hx : x ∈ OpenUnit) : HasDerivAt (Q p d) (Q1 p d x) x := by
  have r := Real.hasDerivAt_rpow_const (p := d - p) (Or.inl hx.1.ne')
  have i := (hasDerivAt_id' x).const_sub 1
  have h0 := hx.1.ne'
  have h1 := sub_ne_zero.mpr hx.2.ne'
  convert ((r.mul (dN d x hx.1)).div (i.pow 3) (pow_ne_zero 3 h1)) using 1
  unfold Q1 H J
  rw [Real.rpow_sub_one h0 (d - p)]
  norm_num
  field_simp
  ring

theorem Q_pos (p : ℝ) {d x : ℝ} (hd : d ∈ OpenUnit) (hx : x ∈ OpenUnit) : 0 < Q p d x :=
  div_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) (N_pos hd hx)) (pow_pos (sub_pos.mpr hx.2) _)

theorem Q_anti {p d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) (h : d ≤ p) :
    StrictAntiOn (Q p d) OpenUnit :=
  anti_from_deriv (fun _ hx => Q_deriv p d hx) fun _ hx =>
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) (H_neg hp hd h hx))
      (pow_pos (sub_pos.mpr hx.2) _)

theorem Q_mono {p d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) (h : 1 + 4 * p ≤ 3 * d) :
    StrictMonoOn (Q p d) OpenUnit :=
  mono_from_deriv (fun _ hx => Q_deriv p d hx) fun _ hx =>
    div_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) (H_pos hp hd h hx))
      (pow_pos (sub_pos.mpr hx.2) _)

theorem Q1_down {p d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) : Down (Q1 p d) := by
  intro x y hx hy hxy h1 h2
  apply H_down hp hd hx hy hxy
  · exact le_of_not_gt fun h => not_lt_of_ge h1 <|
      div_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) h) (pow_pos (sub_pos.mpr hx.2) _)
  · exact le_of_not_gt fun h => not_lt_of_ge h2 <|
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy.1 _) h)
        (pow_pos (sub_pos.mpr hy.2) _)

/-- A level cannot be attained at three distinct points. More strongly,
Q is strictly above the smaller of any two flanking values. -/
theorem Q_no_valley {p d a b c : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < 1) :
    min (Q p d a) (Q p d c) < Q p d b := by
  by_contra! h
  have hb := ha.trans hab
  have hb1 := hbc.trans hc
  obtain ⟨u, hu, hu0⟩ := witness_le hab
    (fun z hz => (Q_deriv p d (x := z) ⟨ha.trans_le hz.1, hz.2.trans_lt hb1⟩).continuousAt.continuousWithinAt)
    (fun z hz => Q_deriv p d ⟨ha.trans hz.1, hz.2.trans hb1⟩) (h.trans (min_le_left _ _))
  obtain ⟨v, hv, hv0⟩ := witness_ge hbc
    (fun z hz => (Q_deriv p d (x := z) ⟨hb.trans_le hz.1, hz.2.trans_lt hc⟩).continuousAt.continuousWithinAt)
    (fun z hz => Q_deriv p d ⟨hb.trans hz.1, hz.2.trans hc⟩) (h.trans (min_le_right _ _))
  exact Q1_down hp hd ⟨ha.trans hu.1, hu.2.trans hb1⟩ ⟨hb.trans hv.1, hv.2.trans hc⟩
    (hu.2.trans hv.1) hu0 hv0

/-- The sample function has strictly negative second derivative. -/
def slopeP (p x : ℝ) := p * x ^ (p - 1)

theorem power_deriv (p : ℝ) {x : ℝ} (hx : x ∈ OpenUnit) :
    HasDerivAt (fun t : ℝ => t ^ p) (slopeP p x) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')

theorem slopeP_deriv (p : ℝ) {x : ℝ} (hx : x ∈ OpenUnit) :
    HasDerivAt (slopeP p) (x ^ (p - 2) * (p * (p - 1))) x := by
  convert (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.1.ne')).const_mul p using 1
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

theorem slopeP_anti {p : ℝ} (hp : p ∈ OpenUnit) : StrictAntiOn (slopeP p) OpenUnit :=
  anti_from_deriv (fun _ hx => slopeP_deriv p hx) fun _ hx =>
    mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _)
      (mul_neg_of_pos_of_neg hp.1 (sub_neg.mpr hp.2))

theorem slopeK_mono {d : ℝ} (hd : d ∈ OpenUnit) : StrictMonoOn (slopeK d) OpenUnit :=
  mono_from_deriv (fun _ hx => slopeK_deriv d d hx) fun _ hx =>
    mul_pos (Real.rpow_pos_of_pos hx.1 _) (Q_pos d hd hx)

end PulseThermal
