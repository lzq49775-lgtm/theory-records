import ExtremeEqual
import ExtremeOptimum
import ExtremePath

/-! Thermal constraints in the original rate variables. Operating branches must
respect the specified cold outlet. Competitors may shut down units.
This file adapts the exchange argument of ExtremeOptimum to a bounded simplex. -/
noncomputable section
namespace Outlet.Extreme
open Set Finset

variable {ι : Type*} [Fintype ι]

def respects (P : ι → UnitHX) (m : ℝ) (x : ι → ℝ) :=
  ∀ i, 0 < x i → m ≤ (P i).cold (x i)

def permitted (P : ι → UnitHX) (w : ι → ℝ) (m : ℝ) : Set (ι → ℝ) :=
  { x | feasible w x ∧ respects P m x }

omit [Fintype ι] in
theorem rate_cap (P : ι → UnitHX) (x : ι → ℝ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    respects P m x ↔ ∀ i, x i ≤ equalFlow (P i) m := by
  constructor
  · intro h i
    obtain ⟨hp,he⟩ := equal_flow_spec (P i) hm
    by_contra! hi
    exact not_le_of_gt ((P i).cold_anti hp hi) (he.le.trans (h i (hp.trans hi)))
  · intro h i hi
    obtain ⟨hp,he⟩ := equal_flow_spec (P i) hm
    exact he.ge.trans ((equal_cold_anti (P i)).antitoneOn hi hp (h i))

theorem compact_permitted (P : ι → UnitHX) (w : ι → ℝ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (hs : (∑ i, w i) = 1) : IsCompact (permitted P w m) := by
  have he : permitted P w m = {x | feasible w x} ∩ Set.Iic (fun i => equalFlow (P i) m) := by
    ext x
    exact and_congr_right (fun _ => rate_cap P x hm)
  rw [he]
  exact (path_feasible_compact w hs).inter_right isClosed_Iic

theorem floor_exchange (p q : UnitHX) {w m : ℝ} (hw : 0 < w) (hm : m ∈ Set.Ioo 0 1) :
    ∃ t, 0 < t ∧ t < w ∧ t < equalFlow p m ∧ q.Q w < p.Q t + q.Q (w-t) := by
  have hgap := sub_pos.mpr (q.cold_bounds hw).2
  have hc := (equal_flow_spec p hm).1
  obtain ⟨t,ht,h⟩ := exists_between (lt_min hc (lt_min hw (lt_min p.hv (mul_pos hgap p.hk))))
  obtain ⟨hcap, h₁⟩ := lt_min_iff.mp h
  obtain ⟨htw, h₂⟩ := lt_min_iff.mp h₁
  obtain ⟨htv, hk⟩ := lt_min_iff.mp h₂
  have hd : q.cold w < p.cold t := by
    have h1 := (optimum_gap p ht htv).trans ((div_lt_iff₀ p.hk).mpr hk)
    linarith only [h1]
  have hp := sub_pos.mpr htw
  have hq := q.cold_anti hp (sub_lt_self w ht)
  refine ⟨t,ht,htw,hcap,?_⟩
  unfold UnitHX.Q
  linarith only [mul_lt_mul_of_pos_left hd ht, mul_lt_mul_of_pos_left hq hp]

theorem floor_reopen (P : ι → UnitHX) (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k)
    {m : ℝ} (hm : m ∈ Set.Ioo 0 1) (hr : respects P m x)
    {i j : ι} (hi : x i = 0) (hj : 0 < x j) :
    ∃ y, feasible x y ∧ respects P m y ∧ total P x < total P y := by
  classical
  have hij : i ≠ j := by
    intro h
    exact hj.ne' (h ▸ hi)
  obtain ⟨t, ht, htw, htcap, hgain⟩ := floor_exchange (P i) (P j) hj hm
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
  refine ⟨y, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hf := hsum (fun _ u => u)
    linarith only [hf]
  · intro k
    dsimp only [y]
    split
    · exact ht.le
    split
    · exact (sub_pos.mpr htw).le
    exact hx k
  · have hc := (rate_cap P x hm).mp hr
    apply (rate_cap P y hm).mpr
    intro k
    by_cases hki : k = i
    · subst k
      simpa [y] using htcap.le
    by_cases hkj : k = j
    · subst k
      simpa [y,hki] using (sub_le_self (x j) ht.le).trans (hc j)
    simpa [y,hki,hkj] using hc k
  · unfold total
    rw [hsum (fun k => (P k).Q), show (P i).Q 0 = 0 by simp [UnitHX.Q]]
    linarith only [hgain]


theorem heat_midpoint (p : UnitHX) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≠ y) :
    p.Q x + p.Q y < 2*p.Q ((x+y)/2) := by
  have hp : 0 < (x+y)/2 := by
    rcases hx.eq_or_lt with e|a
    · have : y ≠ 0 := by intro f; exact h (e.symm.trans f.symm)
      linarith only [hx,hy.lt_of_ne this.symm]
    · linarith only [a,hy]
  have A := p.tangent hp hx (by intro he; apply h; linarith only [he])
  have B := p.tangent hp hy (by intro he; apply h; linarith only [he])
  linarith only [A,B]

theorem floor_unique (P : ι → UnitHX) (w x : ι → ℝ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (hx : x ∈ permitted P w m)
    (hb : ∀ y ∈ permitted P w m, total P y ≤ total P x) :
    ∀ y ∈ permitted P w m, y ≠ x → total P y < total P x := by
  intro y hy hn
  let z := fun i => (x i + y i)/2
  have hz : z ∈ permitted P w m := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp only [z,← sum_div, sum_add_distrib, hx.1.1, hy.1.1]
      ring
    · intro i
      exact div_nonneg (add_nonneg (hx.1.2 i) (hy.1.2 i)) (by norm_num)
    · apply (rate_cap P z hm).mpr
      intro i
      dsimp [z]
      linarith only [(rate_cap P x hm).mp hx.2 i,(rate_cap P y hm).mp hy.2 i]
  have hq : total P x + total P y < 2*total P z := by
    rw [total,total,total,← sum_add_distrib,mul_sum]
    apply sum_lt_sum
    · intro i _
      by_cases he : x i = y i
      · dsimp [z]
        rw [he, show (y i+y i)/2 = y i by ring,two_mul]
      · exact (heat_midpoint _ (hx.1.2 i) (hy.1.2 i) he).le
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hn)
      exact ⟨i,mem_univ _,heat_midpoint _ (hx.1.2 i) (hy.1.2 i) hi⟩
  linarith only [hq,hb z hz]

theorem floor_optimum (P : ι → UnitHX) (w : ι → ℝ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (hs : (∑ i, w i) = 1) (hne : (permitted P w m).Nonempty) :
    ∃ x ∈ permitted P w m, (∀ i, 0 < x i) ∧
      ∀ y ∈ permitted P w m, y ≠ x → total P y < total P x := by
  have hsubset : permitted P w m ⊆ stdSimplex ℝ ι :=
    fun _ h => ⟨h.1.2,h.1.1.trans hs⟩
  obtain ⟨x,hx,hmax⟩ := (compact_permitted P w hm hs).exists_isMaxOn hne
    ((optimum_total_continuous P).mono hsubset)
  have hb : ∀ y ∈ permitted P w m, total P y ≤ total P x := fun _ hh => hmax hh
  have hex : ∃ j, 0 < x j := by
    by_contra! h
    have hn : (∑ j, x j) ≤ 0 := sum_nonpos (fun j _ => h j)
    rw [hx.1.1,hs] at hn
    exact not_le_of_gt one_pos hn
  obtain ⟨j,hj⟩ := hex
  refine ⟨x,hx,?_,floor_unique P w x hm hx hb⟩
  intro i
  rcases (hx.1.2 i).eq_or_lt with hi|hi
  · obtain ⟨y,hy,hr,hg⟩ := floor_reopen P x hx.1.2 hm hx.2 hi.symm hj
    exact False.elim (not_le_of_gt hg (hb y ⟨⟨hy.1.trans hx.1.1,hy.2⟩,hr⟩))
  exact hi

end Outlet.Extreme
