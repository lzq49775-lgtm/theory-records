import PulseThermal.Hermite

/-! Sharp global bounds in the two monotonicity regimes, including equality
witnesses on the compactified time-constant domain. -/

noncomputable section
open Set
namespace PulseThermal

theorem below_tangent {p t x : ℝ} (hp : p ∈ OpenUnit) (ht : t ∈ OpenUnit)
    (hx : x ∈ UnitSeg) (hne : x ≠ t) :
    x ^ p < t ^ p + slopeP p t * (x - t) := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨u, hu, he⟩ := mvt h (Real.continuous_rpow_const hp.1.le).continuousOn
      (fun z hz => power_deriv p ⟨hx.1.trans_lt hz.1, hz.2.trans ht.2⟩)
    have hs := slopeP_anti hp ⟨hx.1.trans_lt hu.1, hu.2.trans ht.2⟩ ht hu.2
    linarith [mul_lt_mul_of_pos_right hs (sub_pos.mpr h)]
  · obtain ⟨u, hu, he⟩ := mvt h (Real.continuous_rpow_const hp.1.le).continuousOn
      (fun z hz => power_deriv p ⟨ht.1.trans hz.1, hz.2.trans_le hx.2⟩)
    have hs := slopeP_anti hp ht ⟨ht.1.trans hu.1, hu.2.trans_le hx.2⟩ hu.1
    linarith [mul_lt_mul_of_pos_right hs (sub_pos.mpr h)]

theorem kernel_anti {p : ℝ} (hp : p ∈ OpenUnit) : StrictAntiOn (kernel p) UnitSeg := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_kernel hp.1).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(kernel_deriv p hx).deriv, slopeK]
  have h := below_tangent hp hx (x := 1) ⟨zero_le_one, le_rfl⟩ (Ne.symm hx.2.ne)
  rw [Real.one_rpow] at h
  unfold slopeP at h
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos (sub_pos.mpr hx.2) 2)

theorem tangent_plane {p d s e t : ℝ} (hp : p ∈ OpenUnit) (ht : t ∈ OpenUnit)
    (he : e ∈ UnitSeg) (hne : e ≠ t) :
    ∃ A B C : ℝ, residual p d s A B C e = 0 ∧ residual p d s A B C t = 0 ∧
      residual1 p d s B C t = 0 := by
  let C := s * (kernel d e - kernel d t - slopeK d t * (e - t)) /
    (e ^ p - t ^ p - slopeP p t * (e - t))
  let B := s * slopeK d t - C * slopeP p t
  let A := s * kernel d t - B * t - C * t ^ p
  have hden : e ^ p - t ^ p - slopeP p t * (e - t) ≠ 0 :=
    ne_of_lt (by linarith [below_tangent hp ht he hne])
  have hc : C * (e ^ p - t ^ p - slopeP p t * (e - t)) =
      s * (kernel d e - kernel d t - slopeK d t * (e - t)) := div_mul_cancel₀ _ hden
  refine ⟨A, B, C, ?_, ?_, ?_⟩
  · unfold residual plane A B
    linarith only [hc]
  · unfold residual plane A
    ring
  · unfold residual1 B
    ring

/-- A pair supported on {e,t}, with the prescribed measured moments. -/
structure PairRep (p m n e : ℝ) where
  t : ℝ
  w : ℝ
  ht : t ∈ OpenUnit
  hw : w ∈ UnitSeg
  first : (1 - w) * e + w * t = m
  second : (1 - w) * e ^ p + w * t ^ p = n

def PairRep.value {p m n e : ℝ} (a : PairRep p m n e) (d : ℝ) : ℝ :=
  (1 - a.w) * kernel d e + a.w * kernel d a.t

theorem PairRep.witness {p m n e : ℝ} (a : PairRep p m n e) (he : e ∈ UnitSeg) :
    ∃ μ : Law, μ.mean = m ∧ μ.moment p = n ∧ ∀ d, μ.peak d = a.value d := by
  refine ⟨Law.pair he (Ioo_subset_Icc_self a.ht) a.hw, ?_, ?_, ?_⟩
  · rw [Law.mean, Law.pair_avg]
    exact a.first
  · rw [Law.moment, Law.pair_avg]
    exact a.second
  · intro d
    rw [Law.peak, Law.pair_avg]
    rfl

theorem Law.avg_plane (μ : Law) (p A B C : ℝ) :
    μ.avg (plane p A B C) = A + B * μ.mean + C * μ.moment p := by
  unfold plane
  rw [Law.avg_add, Law.avg_add, Law.avg_const, Law.avg_scale, Law.avg_scale]
  rfl

theorem PairRep.match_plane {p m n e : ℝ} (a : PairRep p m n e) (d s A B C : ℝ)
    (he : residual p d s A B C e = 0) (ht : residual p d s A B C a.t = 0) :
    A + B * m + C * n = s * a.value d := by
  unfold residual plane at he ht
  unfold value
  linear_combination -B * a.first - C * a.second - (1 - a.w) * he - a.w * ht

/-- The left principal representation maximizes the oriented response. -/
theorem upper_oriented {p d m n s : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (hq : StrictAntiOn (fun x => s * Q p d x) OpenUnit)
    (a : PairRep p m n 0) (μ : Law) (hm : μ.mean = m) (hn : μ.moment p = n) :
    s * μ.peak d ≤ s * a.value d := by
  obtain ⟨A, B, C, he, ht, ht1⟩ := tangent_plane (s := s) (d := d) hp a.ht
    (e := 0) ⟨le_rfl, zero_le_one⟩ a.ht.1.ne
  have h {x : ℝ} (hx : x ∈ UnitSeg) := (residual_jet hp hd s A B C).left_nonpos (residual_down C hq) a.ht he ht ht1 hx
  calc
    _ = μ.avg (fun x => s * kernel d x) := (μ.avg_scale s (kernel d)).symm
    _ ≤ μ.avg (plane p A B C) := μ.avg_mono fun _ hx => sub_nonpos.mp (h hx)
    _ = _ := by rw [μ.avg_plane, hm, hn, a.match_plane d s A B C he ht]

/-- The right principal representation minimizes the oriented response. -/
theorem lower_oriented {p d m n s : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (hq : StrictAntiOn (fun x => s * Q p d x) OpenUnit)
    (b : PairRep p m n 1) (μ : Law) (hm : μ.mean = m) (hn : μ.moment p = n) :
    s * b.value d ≤ s * μ.peak d := by
  obtain ⟨A, B, C, he, ht, ht1⟩ := tangent_plane (s := s) (d := d) hp b.ht
    (e := 1) ⟨zero_le_one, le_rfl⟩ b.ht.2.ne'
  have h {x : ℝ} (hx : x ∈ UnitSeg) := (residual_jet hp hd s A B C).right_nonneg (residual_down C hq) b.ht he ht ht1 hx
  calc
    _ = μ.avg (plane p A B C) := by rw [μ.avg_plane, hm, hn, b.match_plane d s A B C he ht]
    _ ≤ μ.avg (fun x => s * kernel d x) := μ.avg_mono fun _ hx => sub_nonneg.mp (h hx)
    _ = _ := μ.avg_scale s (kernel d)

theorem short_bounds {p d m n : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) (h : d ≤ p)
    (a : PairRep p m n 0) (b : PairRep p m n 1)
    (μ : Law) (hm : μ.mean = m) (hn : μ.moment p = n) :
    b.value d ≤ μ.peak d ∧ μ.peak d ≤ a.value d := by
  have hq : StrictAntiOn (fun x => 1 * Q p d x) OpenUnit := by
    simpa only [one_mul] using Q_anti hp hd h
  simpa only [one_mul] using And.intro (lower_oriented hp hd hq b μ hm hn)
    (upper_oriented hp hd hq a μ hm hn)

theorem long_bounds {p d m n : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (h : 1 + 4 * p ≤ 3 * d) (a : PairRep p m n 0) (b : PairRep p m n 1)
    (μ : Law) (hm : μ.mean = m) (hn : μ.moment p = n) :
    a.value d ≤ μ.peak d ∧ μ.peak d ≤ b.value d := by
  have hq : StrictAntiOn (fun x => -1 * Q p d x) OpenUnit := by
    intro x hx y hy hxy
    simpa only [neg_one_mul, neg_lt_neg_iff] using Q_mono hp hd h hx hy hxy
  simpa only [neg_one_mul, neg_le_neg_iff] using And.intro (upper_oriented hp hd hq a μ hm hn)
    (lower_oriented hp hd hq b μ hm hn)

end PulseThermal
