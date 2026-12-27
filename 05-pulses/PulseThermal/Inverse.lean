import PulseThermal.Half

/-! Exact inversion at half duty. A single record admits a compact law at
a given DC resistance if and only if that resistance is in a closed interval.
A family of such records need only share the resistance in this relaxation. -/

noncomputable section
open Set
namespace PulseThermal.Half

def rLo (X Y H : ℝ) :=
  H + (Y-X)/2 + Real.sqrt ((H-X)^2 + ((Y-X)/2)^2)

def rHi (X Y H : ℝ) := 2*H - X^2/Y

def Record (μ : Law) (R X Y H : ℝ) :=
  X = R * μ.step (1/2) ∧ Y = R * μ.step 1 ∧ H = R * μ.peak (1/2)

theorem attainable_between {p m n d a b z : ℝ} {l u : Law}
    (hl : Fits l p m n) (hu : Fits u p m n)
    (ha : a = l.peak d) (hb : b = u.peak d) (hz : z ∈ Icc a b) :
    ∃ μ : Law, Fits μ p m n ∧ μ.peak d = z ∧ (l.Physical → u.Physical → μ.Physical) := by
  rcases (hz.1.trans hz.2).eq_or_lt with e | h
  · exact ⟨l, hl, ha.symm.trans (le_antisymm hz.1 (hz.2.trans_eq e.symm)), fun f _ => f⟩
  let w := (z-a)/(b-a)
  have hp := sub_pos.mpr h
  have hw : w ∈ UnitSeg := ⟨div_nonneg (sub_nonneg.mpr hz.1) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right hz.2 a)⟩
  refine ⟨l.mix u hw, ⟨?_, ?_⟩, ?_, fun f g => Law.mix_physical f g hw⟩
  · rw [Law.mean, Law.mix_avg]
    change blend w l.mean u.mean = _
    rw [hl.1, hu.1, blend_self]
  · rw [Law.moment, Law.mix_avg]
    change blend w (l.moment p) (u.moment p) = _
    rw [hl.2, hu.2, blend_self]
  · rw [Law.peak, Law.mix_avg]
    change blend w (l.peak d) (u.peak d) = _
    rw [← ha, ← hb]
    have he : w*(b-a) = z-a := div_mul_cancel₀ _ hp.ne'
    unfold blend
    linarith only [he]

theorem calibrated {R X Y : ℝ} (hx : 0 < X) (hxy : X < Y) (hyr : Y < R) :
    lower R X Y = R * (1/2 + (1-(1-X/R))^2/(2*(1-(1-Y/R)))) ∧
    upper R X Y = R * (1 - (1-X/R)^2/((1-Y/R)+(1-X/R))) := by
  have hy := hx.trans hxy
  have hr := hy.trans hyr
  have hd : 0 < 2*R-X-Y := by linarith
  constructor
  · unfold lower
    rw [sub_sub_cancel, sub_sub_cancel]
    field_simp
    ring
  · unfold upper
    rw [show 1-Y/R+(1-X/R) = (2*R-X-Y)/R by field_simp; ring]
    field_simp
    ring

theorem gap_feasible {R X Y : ℝ} (hx : 0 < X) (hxy : X < Y) (hyr : Y < R)
    (h : lower R X Y ≤ upper R X Y) : Feasible (1/2) (1-Y/R) (1-X/R) := by
  have hy := hx.trans hxy
  have hr := hy.trans hyr
  have hd : 0 < 2*R-X-Y := by linarith
  have hid : upper R X Y - lower R X Y =
      (Y-X)*(R*(2*X-Y)-X^2)/(2*Y*(2*R-X-Y)) := by
    unfold upper lower
    field_simp
    ring
  have h0 := sub_nonneg.mpr h
  rw [hid, le_div_iff₀ (by positivity), zero_mul] at h0
  have hq := nonneg_of_mul_nonneg_right h0 (sub_pos.mpr hxy)
  have hm : 1-Y/R ∈ OpenUnit :=
    ⟨sub_pos.mpr ((div_lt_one hr).mpr hyr), sub_lt_self _ (div_pos hy hr)⟩
  refine ⟨hm, sub_lt_sub_left ((div_lt_div_iff_of_pos_right hr).mpr hxy) _, ?_⟩
  have hs : (1-X/R)^2 ≤ 1-Y/R := by
    field_simp
    rw [div_le_div_iff₀ (sq_pos_of_pos hr) hr]
    linarith only [mul_nonneg hr.le hq]
  have hn := Real.rpow_nonneg hm.1.le (1/2 : ℝ)
  nlinarith only [hn, hs, square hm.1.le]

theorem record_iff {R X Y H : ℝ} (hx : 0 < X) (hxy : X < Y) (hyr : Y < R) :
    (∃ μ : Law, Record μ R X Y H) ↔ lower R X Y ≤ H ∧ H ≤ upper R X Y := by
  have hy := hx.trans hxy
  have hr := hy.trans hyr
  have ht := calibrated hx hxy hyr
  constructor
  · rintro ⟨μ, hX, hY, hH⟩
    rw [Law.step_eq] at hX
    rw [Law.step_one] at hY
    have hm : 1-Y/R = μ.mean := by rw [hY, mul_div_cancel_left₀ _ hr.ne', sub_sub_cancel]
    have hn : 1-X/R = μ.moment (1/2) := by rw [hX, mul_div_cancel_left₀ _ hr.ne', sub_sub_cancel]
    have hf : Feasible (1/2) μ.mean (μ.moment (1/2)) := by
      have h1 : μ.mean ∈ OpenUnit := by
        rw [← hm]
        exact ⟨sub_pos.mpr ((div_lt_one hr).mpr hyr), sub_lt_self _ (div_pos hy hr)⟩
      refine ⟨h1, ?_, ?_⟩
      · rw [← hn, ← hm]
        exact sub_lt_sub_left ((div_lt_div_iff_of_pos_right hr).mpr hxy) _
      · have ha : μ.moment (1/2) ≤ μ.avg (fun x =>
            μ.mean ^ (1/2 : ℝ) + slopeP (1/2) μ.mean * (x-μ.mean)) := by
          apply μ.avg_mono
          intro x h
          by_cases e : x = μ.mean
          · subst x
            simp
          exact (below_tangent unit h1 h e).le
        rw [Law.avg_add, Law.avg_const, Law.avg_scale, Law.avg_sub, Law.avg_const] at ha
        change μ.moment (1/2) ≤ μ.mean ^ (1/2 : ℝ) +
          slopeP (1/2) μ.mean * (μ.mean - μ.mean) at ha
        simpa only [sub_self, mul_zero, add_zero] using ha
    rw [ht.1, ht.2, hm, hn, hH]
    obtain ⟨hl,hu⟩ := (sharp hf).2 μ ⟨rfl,rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left hl hr.le, mul_le_mul_of_nonneg_left hu hr.le⟩
  · rintro ⟨hl,hu⟩
    have hf := gap_feasible hx hxy hyr (hl.trans hu)
    obtain ⟨l, u, hf1, hf2, e1, e2⟩ := (sharp hf).1
    rw [ht.1] at hl
    rw [ht.2] at hu
    obtain ⟨μ, hμ, he, _⟩ := attainable_between hf1 hf2 e1.symm e2.symm
      (z := H/R) ⟨(le_div_iff₀' hr).mpr hl, (div_le_iff₀' hr).mpr hu⟩
    refine ⟨μ, ?_, ?_, ?_⟩
    · rw [Law.step_eq, hμ.2, sub_sub_cancel, mul_div_cancel₀ _ hr.ne']
    · rw [Law.step_one, hμ.1, sub_sub_cancel, mul_div_cancel₀ _ hr.ne']
    · rw [he, mul_div_cancel₀ _ hr.ne']

theorem rLo_gt {X Y H : ℝ} (_hxy : X < Y) (hxh : X < H) : Y < rLo X Y H := by
  have hs := Real.le_sqrt_of_sq_le (show ((Y-X)/2)^2 ≤ (H-X)^2+((Y-X)/2)^2 from
    le_add_of_nonneg_left (sq_nonneg _))
  unfold rLo
  linarith

theorem inverse {R X Y H : ℝ} (hx : 0 < X) (hxy : X < Y) (hxh : X < H) :
    (Y < R ∧ ∃ μ : Law, Record μ R X Y H) ↔ R ∈ Icc (rLo X Y H) (rHi X Y H) := by
  by_cases hyr : Y < R
  · have hd : 0 < 2*R-X-Y := by linarith
    let c := H+(Y-X)/2
    let q := (H-X)^2+((Y-X)/2)^2
    have hq : 0 ≤ q := by unfold q; positivity
    have hleft : c - Real.sqrt q < R := by
      have hs := Real.le_sqrt_of_sq_le (show (H-X)^2 ≤ q from le_add_of_nonneg_right (sq_nonneg _))
      unfold c
      linarith
    have eq : (R-(c-Real.sqrt q))*(R-(c+Real.sqrt q)) =
        (R-H)*(2*R-X-Y)-(R-X)^2 := by
      have hs := Real.sq_sqrt hq
      unfold q c at *
      linarith only [hs]
    have hl : H ≤ upper R X Y ↔ rLo X Y H ≤ R := by
      rw [upper, le_sub_comm, div_le_iff₀ hd, ← sub_nonneg, ← eq]
      exact mul_nonneg_iff_of_pos_left (sub_pos.mpr hleft) |>.trans sub_nonneg
    have hu : lower R X Y ≤ H ↔ R ≤ rHi X Y H := by
      unfold lower rHi
      rw [show X^2/(2*Y) = X^2/Y/2 by ring]
      constructor <;> intro e <;> linarith
    rw [and_iff_right hyr, record_iff hx hxy hyr, hl, hu, mem_Icc, and_comm]
  · exact iff_of_false (fun h => hyr h.1) (fun h => hyr ((rLo_gt hxy hxh).trans_le h.1))

theorem common_dc {ι : Type} {X Y H : ι → ℝ} (hx : ∀ i, 0 < X i)
    (hxy : ∀ i, X i < Y i) (hxh : ∀ i, X i < H i) :
    (∃ R : ℝ, ∀ i, Y i < R ∧ ∃ μ : Law, Record μ R (X i) (Y i) (H i)) ↔
    ∃ R : ℝ, ∀ i, R ∈ Icc (rLo (X i) (Y i) (H i)) (rHi (X i) (Y i) (H i)) :=
  exists_congr fun _ => forall_congr' fun i => inverse (hx i) (hxy i) (hxh i)

end PulseThermal.Half
