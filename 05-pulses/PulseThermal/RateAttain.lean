import PulseThermal.RatePack

/-! For every strictly positive common error allowance and every duty,
the two-time infimum is attained. No compactness of the original
time domain or of the family of estimators is assumed. -/
noncomputable section
open Set
namespace PulseThermal.Free

abbrev Params := Fin 6 → ℝ
def low (e : ℝ) : Params := ![0,-(1/e),-(1/e),0,0,0]
def high (e : ℝ) : Params := ![2,1/e,1/e,1,1,1]
def tests (d e : ℝ) : Set Params :=
  {w | ∀ x ∈ OpenUnit, |kernel d x-compactPlane (w 0) (w 1) (w 2) (w 3) (w 4) x| ≤
    w 5 - cost (w 1) (w 2) e}
def admissible (d e : ℝ) := Icc (low e) (high e) ∩ tests d e

theorem parameter_compact (d e : ℝ) : IsCompact (admissible d e) := by
  apply isCompact_Icc.inter_right
  have eq : tests d e = ⋂ x ∈ OpenUnit, {w : Params |
      |kernel d x-compactPlane (w 0) (w 1) (w 2) (w 3) (w 4) x| ≤ w 5-cost (w 1) (w 2) e} := by
    ext w
    simp only [tests,mem_setOf_eq,mem_iInter]
  rw [eq]
  apply isClosed_biInter
  intro x hx
  have hp := Real.continuous_rpow_const (neg_pos.mpr (Real.log_neg hx.1 hx.2)).le
  have c (i : Fin 6) : Continuous (fun w : Params => w i) := continuous_apply i
  exact isClosed_le (continuous_const.sub (((c 0).add ((c 1).mul (hp.comp (c 3)))).add
    ((c 2).mul (hp.comp (c 4))))).abs
    ((c 5).sub (((c 1).abs.add (c 2).abs).mul continuous_const))

variable {d e a b c u v r : ℝ}

theorem zero_rule (hd : d ∈ OpenUnit) (he : 0 < e) :
    ∃ w ∈ admissible d e, w 5 = 1 := by
  refine ⟨![0,0,0,0,0,1],⟨⟨?_,?_⟩,?_⟩,rfl⟩
  · intro i
    fin_cases i <;> simp [low,he.le]
  · intro i
    fin_cases i <;> simp [high,he.le]
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  have hu := (kernel_anti hd).antitoneOn (show (0:ℝ) ∈ UnitSeg from ⟨le_rfl,zero_le_one⟩) hx' hx.1.le
  have hl := (kernel_anti hd).antitoneOn hx' (show (1:ℝ) ∈ UnitSeg from ⟨zero_le_one,le_rfl⟩) hx.2.le
  rw [kernel_zero hd.1] at hu
  rw [kernel_one] at hl
  simpa [compactPlane,cost,abs_of_pos (hd.1.trans_le hl)] using hu

theorem package_rule (hd : d ∈ OpenUnit) (he : 0 < e) (hu : 0 < u) (hv : 0 < v)
    (hr : r ≤ 1) (h : ∀ x ∈ UnitSeg, |kernel d x-plane u v a b c x| ≤ r-cost b c e) :
    ∃ w ∈ admissible d e, w 5 = r := by
  have h0 := h 0 ⟨le_rfl,zero_le_one⟩
  rw [kernel_zero hd.1,plane,Real.zero_rpow hu.ne',Real.zero_rpow hv.ne'] at h0
  simp only [mul_zero,add_zero] at h0
  have hcost : 0 ≤ cost b c e := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) he.le
  have hc : cost b c e ≤ r := sub_nonneg.mp ((abs_nonneg _).trans h0)
  have ha : 0 ≤ a ∧ a ≤ 2 := by
    constructor <;> linarith only [abs_le.mp h0,hcost,hr]
  have hbc : |b|+|c| ≤ 1/e := (le_div_iff₀ he).mpr (hc.trans hr)
  have hb1 := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg c)).trans hbc)
  have hc1 := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg b)).trans hbc)
  have eu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
  have ev := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le)
  refine ⟨![a,b,c,Real.exp (-u),Real.exp (-v),r],⟨⟨?_,?_⟩,?_⟩,rfl⟩
  · intro i
    fin_cases i
    · exact ha.1
    · exact hb1.1
    · exact hc1.1
    · exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le
    · exact hcost.trans hc
  · intro i
    fin_cases i
    · exact ha.2
    · exact hb1.2
    · exact hc1.2
    · exact eu
    · exact ev
    · exact hr
  intro x hx
  change |kernel d x-compactPlane a b c (Real.exp (-u)) (Real.exp (-v)) x| ≤ r-cost b c e
  rw [compactPlane,swap_power hx.1,swap_power hx.1]
  exact h x (Ioo_subset_Icc_self hx)

theorem positive_attainment (hd : d ∈ OpenUnit) (he : 0 < e) :
    IsLeast (noiseBounds d e) (optimum d e) := by
  obtain ⟨w₀,h₀,hw₀⟩ := zero_rule hd he
  obtain ⟨w,hw,hm⟩ := (parameter_compact d e).exists_isMinOn ⟨_,h₀⟩
    (continuous_apply (5 : Fin 6)).continuousOn
  have hit : w 5 ∈ noiseBounds d e := restore hd he.le
    ⟨hw.1.1 3,hw.1.2 3⟩ ⟨hw.1.1 4,hw.1.2 4⟩ hw.2
  have least : IsLeast (noiseBounds d e) (w 5) := by
    refine ⟨hit,?_⟩
    rintro r ⟨u,v,hu,hv,h⟩
    rcases le_total 1 r with hl|hr
    · exact le_trans (hm h₀) (hw₀.trans_le hl)
    obtain ⟨a,b,c,H⟩ := h.plane_bound hd.1 hu (hu.trans hv) he.le
    obtain ⟨t,ht,ht'⟩ := package_rule hd he hu (hu.trans hv) hr H
    exact (hm ht).trans_eq ht'
  rwa [optimum,least.csInf_eq]

end PulseThermal.Free
