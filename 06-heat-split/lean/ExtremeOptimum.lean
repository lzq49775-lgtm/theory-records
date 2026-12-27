import ExtremeBase
import Mathlib.Analysis.Convex.Topology

/-!
An attained positive optimum for any finite nonempty network with unit total.
For a closed branch the value at zero is used only for heat. Reopening with a
small positive flow strictly improves any boundary allocation.
-/
noncomputable section
namespace Outlet.Extreme
open Adjust Finset Filter
open scoped Topology

theorem optimum_Q_continuous (p : UnitHX) : ContinuousOn p.Q (Set.Ici 0) := by
  intro x hx
  rcases (show 0 ≤ x from hx).eq_or_lt with h | h
  · subst x
    have hq : ∀ᶠ t in 𝓝[Set.Ici (0 : ℝ)] 0, 0 ≤ p.Q t ∧ p.Q t ≤ t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases (show 0 ≤ t from ht).eq_or_lt with he | hp
      · subst t
        simp [UnitHX.Q]
      obtain ⟨hc, hu⟩ := p.cold_bounds hp
      exact ⟨(mul_pos hp hc).le, (mul_lt_of_lt_one_right hp hu).le⟩
    change Tendsto p.Q _ (𝓝 (p.Q 0))
    rw [show p.Q 0 = 0 by simp [UnitHX.Q]]
    exact squeeze_zero' (hq.mono fun _ h => h.1) (hq.mono fun _ h => h.2)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  exact (p.Q_diff h).continuousAt.continuousWithinAt

/-- A one-sided estimate on the cold terminal gap for a small positive flow. -/
theorem optimum_gap (p : UnitHX) {t : ℝ} (ht : 0 < t) (hv : t < p.v) :
    1 - p.cold t < t / p.k := by
  have hz : 0 < p.z t := by
    rw [p.z_physical]
    apply mul_pos p.hk
    apply sub_pos.mpr
    simpa only [one_div] using one_div_lt_one_div_of_lt ht hv
  have he : 1 < E (p.z t) := by simpa [E] using E_strict hz
  have ho : p.k < t * p.odds t := by
    rw [UnitHX.odds, UnitHX.a, ← mul_assoc, mul_left_comm t, mul_inv_cancel₀ ht.ne', mul_one]
    exact lt_mul_of_one_lt_right p.hk he
  have hd := add_pos one_pos (p.odds_pos ht)
  calc
    _ = 1 / (1 + p.odds t) := by
      rw [UnitHX.cold]
      field_simp
    _ < _ := by
      rw [div_lt_div_iff₀ hd p.hk]
      linarith only [ho, ht]

/-- A donor with flow w > 0 loses less than t times its original cold
outlet. The newly opened receiver can return strictly more than that. -/
theorem optimum_exchange (p q : UnitHX) {w : ℝ} (hw : 0 < w) :
    ∃ t, 0 < t ∧ t < w ∧ q.Q w < p.Q t + q.Q (w-t) := by
  have hgap := sub_pos.mpr (q.cold_bounds hw).2
  obtain ⟨t,ht,hm⟩ := exists_between (lt_min hw (lt_min p.hv (mul_pos hgap p.hk)))
  obtain ⟨htw, h⟩ := lt_min_iff.mp hm
  obtain ⟨htv, hk⟩ := lt_min_iff.mp h
  have hc : q.cold w < p.cold t := by
    have h1 := (optimum_gap p ht htv).trans ((div_lt_iff₀ p.hk).mpr hk)
    linarith only [h1]
  have hd := sub_pos.mpr htw
  have hq := q.cold_anti hd (sub_lt_self w ht)
  refine ⟨t, ht, htw, ?_⟩
  unfold UnitHX.Q
  linarith only [mul_lt_mul_of_pos_left hc ht, mul_lt_mul_of_pos_left hq hd]

variable {ι : Type*} [Fintype ι]

theorem optimum_total_continuous (P : ι → UnitHX) :
    ContinuousOn (total P) (stdSimplex ℝ ι) := by
  apply continuousOn_finset_sum (f := fun i (x : ι → ℝ) => (P i).Q (x i))
  intro i _
  exact (optimum_Q_continuous (P i)).comp (continuous_apply i).continuousOn
    (fun _ hx => hx.1 i)

/-- Any nonnegative allocation with one closed and one open branch can be
improved by changing just that pair. The total flow need not be one. -/
theorem optimum_reopen (P : ι → UnitHX) (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k)
    {i j : ι} (hi : x i = 0) (hj : 0 < x j) :
    ∃ y, feasible x y ∧ total P x < total P y := by
  classical
  have hij : i ≠ j := by
    intro h
    exact hj.ne' (h ▸ hi)
  obtain ⟨t, ht, htw, hgain⟩ := optimum_exchange (P i) (P j) hj
  let y := fun k => if k = i then t else if k = j then x j - t else x k
  have hsum : ∀ f : ι → ℝ → ℝ,
      (∑ k, f k (y k)) = (∑ k, f k (x k)) + (f i t - f i 0) +
        (f j (x j - t) - f j (x j)) := by
    intro f
    have h : ∀ k, f k (y k) = f k (x k) + (if k = i then f i t - f i 0 else 0) +
        (if k = j then f j (x j - t) - f j (x j) else 0) := by
      intro k
      by_cases hk : k = i
      · subst k
        simp [y, hi, hij]
      by_cases hl : k = j
      · subst k
        simp [y, hk]
      simp [y, hk, hl]
    simp_rw [h]
    simp [sum_add_distrib]
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · have hf := hsum (fun _ u => u)
    linarith only [hf]
  · intro k
    dsimp only [y]
    split
    · exact ht.le
    split
    · exact (sub_pos.mpr htw).le
    exact hx k
  · unfold total
    rw [hsum (fun k => (P k).Q), show (P i).Q 0 = 0 by simp [UnitHX.Q]]
    linarith only [hgain]

theorem positive_optimum {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → UnitHX) :
    ∃ x : ι → ℝ, (∑ i, x i) = 1 ∧ (∀ i, 0 < x i) ∧ UniqueBest P x := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨x, hx, hm⟩ := (isCompact_stdSimplex ι).exists_isMaxOn
    ⟨_, single_mem_stdSimplex ℝ i₀⟩ (optimum_total_continuous P)
  have hb : Best P x := by
    intro y hy
    exact hm ⟨hy.2, hy.1.trans hx.2⟩
  have hex : ∃ j, 0 < x j := by
    by_contra hn
    have hnp : ∀ j, x j ≤ 0 := fun j => le_of_not_gt (fun hj => hn ⟨j, hj⟩)
    have h := sum_nonpos (s := univ) (fun j _ => hnp j)
    rw [hx.2] at h
    exact not_le_of_gt one_pos h
  obtain ⟨j, hj⟩ := hex
  have hp : ∀ i, 0 < x i := by
    intro i
    rcases (hx.1 i).eq_or_lt with hi | hi
    · obtain ⟨y, hy, h⟩ := optimum_reopen P x hx.1 hi.symm hj
      exact False.elim (not_le_of_gt h (hb y hy))
    exact hi
  exact ⟨x, hx.2, hp, unique_best hp (stationary hp hb)⟩

end Outlet.Extreme
