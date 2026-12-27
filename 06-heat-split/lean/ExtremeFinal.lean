import ExtremeRange
import ExtremeDecimal

/-! Unrestricted terminal-temperature ratios. Every comparison, including
closures, lies strictly below the certified constant. For every fixed
cardinality >= 2 the unique optima realize the entire nonnegative interval
below that constant. Flows in the realization are normalized to sum to 1. -/
noncomputable section
namespace Outlet.Extreme
open Set

def optimalGains (ι : Type*) [Fintype ι] : Set ℝ :=
  {q | ∃ r : ℝ, 0 < r ∧ r < 1 ∧ q ∈ optimalSet ι r}

def loss (q : ℝ) := q/(1+q)

theorem loss_change {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    loss (B/A - 1) = (B-A)/B := by
  rw [loss, show 1+(B/A-1) = B/A by ring, div_div_eq_mul_div]
  field_simp

theorem loss_strict {q z : ℝ} (hq : 0 ≤ q) (h : q < z) : loss q < loss z := by
  have hz := lt_of_le_of_lt hq h
  rw [loss,loss,div_lt_div_iff₀ (by linarith : 0 < 1+q) (by linarith : 0 < 1+z)]
  linarith only [h]

theorem loss_image (b : ℝ) (hb : 0 ≤ b) : loss '' Ico 0 b = Ico 0 (loss b) := by
  ext x
  constructor
  · rintro ⟨q,⟨hq,hlt⟩,rfl⟩
    exact ⟨div_nonneg hq (by linarith), loss_strict hq hlt⟩
  intro h
  obtain ⟨hx,hlt⟩ := h
  · have h1 : loss b < 1 := by
      rw [loss, div_lt_iff₀ (by linarith : 0 < 1+b)]
      linarith
    have hk : 0 < 1-x := sub_pos.mpr (hlt.trans h1)
    refine ⟨x/(1-x),⟨div_nonneg hx hk.le,?_⟩,?_⟩
    · rw [div_lt_iff₀ hk]
      rw [loss, lt_div_iff₀ (by linarith : 0 < 1+b)] at hlt
      linarith only [hlt]
    · have e : 1+x/(1-x) = 1/(1-x) := by field_simp
      rw [loss,e]
      field_simp

theorem gain_range_at_peak (ι : Type*) [Fintype ι] [Nontrivial ι] {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1)
    (hm : ∀ z : ℝ, 0 < z → z < 1 → z ≠ r → bound z < bound r) :
    optimalGains ι = Ico 0 (bound r) := by
  ext q
  constructor
  · rintro ⟨z,hz,hz1,hq⟩
    obtain ⟨h0,h1⟩ := optimal_set_upper ι z hz hz1 hq
    refine ⟨h0,h1.trans_le ?_⟩
    by_cases he : z = r
    · rw [he]
    · exact (hm z hz hz1 he).le
  intro h
  exact ⟨r,hr,hr1,(optimal_range ι r hr hr1).symm ▸ h⟩

theorem universal_bound_at_peak {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℝ}
    (hm : ∀ z : ℝ, 0 < z → z < 1 → z ≠ r → bound z < bound r)
    (P : ι → UnitHX) (w x : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hc : ∀ i j, (P i).cold (w i) = (P j).cold (w j)) (hf : feasible w x) :
    total P x / total P w - 1 < bound r := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨h0,h1⟩ := (P j).cold_bounds (hw j)
  have hu := strict_upper P w x _ h0 h1 hw (fun i => hc i j) hf
  by_cases he : (P j).cold (w j) = r
  · rwa [he] at hu
  · exact hu.trans (hm _ h0 h1 he)

theorem unrestricted_result (ι : Type*) [Fintype ι] [Nontrivial ι] :
    ∃ r : ℝ, 0.720432194319826732194 < r ∧ r < 0.720432194319826732195 ∧
      0.06990551024253262762 < bound r ∧ bound r < 0.06990551024253262763 ∧
      0.06533802244525876434 < loss (bound r) ∧ loss (bound r) < 0.06533802244525876436 ∧
      (∀ z : ℝ, 0 < z → z < 1 → z ≠ r → bound z < bound r) ∧
      (∀ (P : ι → UnitHX) (w x : ι → ℝ), (∀ i, 0 < w i) →
        (∀ i j, (P i).cold (w i) = (P j).cold (w j)) → feasible w x →
        total P x / total P w - 1 < bound r) ∧
      optimalGains ι = Ico 0 (bound r) ∧
      loss '' optimalGains ι = Ico 0 (loss (bound r)) := by
  obtain ⟨r,h0,h1,hl,hu,hm⟩ := unique_peak_decimal
  have hr : 0 < r := lt_trans (by norm_num) h0
  have hr1 : r < 1 := lt_trans h1 (by norm_num)
  have hpos : 0 ≤ bound r := le_trans (by norm_num) hl.le
  have hg := gain_range_at_peak ι hr hr1 hm
  have hlo := loss_strict (by norm_num) hl
  have hhi := loss_strict hpos hu
  refine ⟨r,h0,h1,hl,hu,lt_trans ?_ hlo,lt_trans hhi ?_,hm,
    universal_bound_at_peak hm,hg,?_⟩
  · norm_num [loss]
  · norm_num [loss]
  · rw [hg, loss_image _ hpos]

theorem strict_decimal_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → UnitHX) (w x : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hc : ∀ i j, (P i).cold (w i) = (P j).cold (w j)) (hf : feasible w x) :
    100 * (total P x / total P w - 1) < 6.990551024253262763 := by
  obtain ⟨_,_,_,_,hu,hm⟩ := unique_peak_decimal
  linarith only [(universal_bound_at_peak hm P w x hw hc hf).trans hu]

end Outlet.Extreme
