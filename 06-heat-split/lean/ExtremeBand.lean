import ExtremeBase

/-! An initial band of log terminal ratios contains every intermediate
value during a straight move to the true optimal split (Lemma 3). -/
namespace Outlet.Extreme
open Finset Set

theorem band_z_anti (p : UnitHX) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    p.z y ≤ p.z x := by
  apply sub_le_sub_right
  apply mul_le_mul_of_nonneg_left _ p.hk.le
  simpa only [one_div] using one_div_le_one_div_of_le hx h

theorem band_order {p q : UnitHX} {x y : ℝ} (hx : 0 < x)
    (hc : p.cold x < q.cold y) (hg : p.g x = q.g y) : q.z y < p.z x := by
  by_contra! h
  have h1 : p.cold x ^ 2 < q.cold y ^ 2 :=
    pow_lt_pow_left₀ hc (p.cold_bounds hx).1.le (by norm_num)
  have h2 := mul_lt_mul_of_pos_right h1 (gain_bounds (p.z x)).1
  have h3 := mul_le_mul_of_nonneg_left (gain_strict.monotone h) (sq_nonneg (q.cold y))
  exact (h2.trans_le h3).ne hg

theorem band_sum {ι : Type*} [Fintype ι] {w x : ι → ℝ} {i : ι}
    (hs : ∑ j, x j = ∑ j, w j) (hi : w i < x i) :
    ∃ j, x j < w j := by
  by_contra! h
  have ht : ∑ j, w j < ∑ j, x j := sum_lt_sum (fun j _ => h j) ⟨i,mem_univ _,hi⟩
  exact ht.ne hs.symm

theorem band_optimal {ι : Type*} [Fintype ι] (P : ι → UnitHX) (w x : ι → ℝ)
    (l h : ℝ) (hw : ∀ i, 0 < w i) (hc : ∀ i j, (P i).cold (w i) = (P j).cold (w j))
    (hi : ∀ i, (P i).z (w i) ∈ Icc l h) (hf : feasible w x)
    (hx : ∀ i, 0 < x i) (hb : Best P x) :
    ∀ i, (P i).z (x i) ∈ Icc l h := by
  have hg := stationary hx hb
  have ho (i j : ι) (ha : w i < x i) (hd : x j < w j) :
      (P j).z (x j) < (P i).z (x i) := by
    apply band_order (hx i) _ (hg i j)
    exact ((P i).cold_anti (hw i) ha).trans
      ((hc i j).trans_lt ((P j).cold_anti (hx j) hd))
  intro i
  rcases lt_trichotomy (w i) (x i) with a|e|d
  · obtain ⟨j,b⟩ := band_sum hf.1 a
    have hz := ((hi j).1.trans (band_z_anti _ (hx j) b.le)).trans (ho i j a b).le
    exact ⟨hz,(band_z_anti _ (hw i) a.le).trans (hi i).2⟩
  · rw [← e]
    exact hi i
  · obtain ⟨j,b⟩ := band_sum hf.1.symm d
    have hz := ((ho j i b d).le.trans (band_z_anti _ (hw j) b.le)).trans (hi j).2
    exact ⟨(hi i).1.trans (band_z_anti _ (hx i) d.le),hz⟩

theorem band_segment (p : UnitHX) {w x l h t : ℝ} (hw : 0 < w) (hx : 0 < x)
    (a : p.z w ∈ Icc l h) (b : p.z x ∈ Icc l h) (ht : t ∈ Icc (0:ℝ) 1) :
    p.z ((1-t)*w+t*x) ∈ Icc l h := by
  have go {y z v : ℝ} (hy : 0 < y) (hey : p.z y ∈ Icc l h) (hez : p.z z ∈ Icc l h)
      (h₁ : y ≤ v) (h₂ : v ≤ z) : p.z v ∈ Icc l h :=
    ⟨hez.1.trans (band_z_anti _ (hy.trans_le h₁) h₂),
     (band_z_anti _ hy h₁).trans hey.2⟩
  rcases le_total w x with e|e
  · apply go hw a b <;> linarith only [mul_nonneg ht.1 (sub_nonneg.mpr e),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr e)]
  · apply go hx b a <;> linarith only [mul_nonneg ht.1 (sub_nonneg.mpr e),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr e)]

theorem band_path {ι : Type*} [Fintype ι] (P : ι → UnitHX) (w x : ι → ℝ)
    (l h : ℝ) (hw : ∀ i, 0 < w i) (hc : ∀ i j, (P i).cold (w i) = (P j).cold (w j))
    (hi : ∀ i, (P i).z (w i) ∈ Icc l h) (hf : feasible w x)
    (hx : ∀ i, 0 < x i) (hb : Best P x) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ i, (P i).z ((1-t)*w i+t*x i) ∈ Icc l h :=
  fun i => band_segment _ (hw i) (hx i) (hi i) (band_optimal P w x l h hw hc hi hf hx hb i) ht

end Outlet.Extreme
