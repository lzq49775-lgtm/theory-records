import FloorResidual

/-! Retaining a fraction of each branch's own cold temperature rise.
The adjusted split is independent of prices and works for all positive
price vectors at once. The comparison split need not be optimal. -/
noncomputable section
namespace Outlet.Extreme
open Set Finset

/-- At positive flow the heat is strictly increasing and its increment
is smaller than the flow increment in normalized units. -/
theorem protect_heat (p : UnitHX) {s t : ℝ} (hs : 0 < s) (h : s < t) :
    p.Q s < p.Q t ∧ p.Q t - p.Q s < t - s := by
  have ht := hs.trans h
  have h1 := p.tangent ht hs.le h.ne
  have h2 := p.tangent hs ht.le h.ne'
  constructor
  · linarith only [h1, mul_neg_of_pos_of_neg (p.g_bounds ht).1 (sub_neg.mpr h)]
  · exact h2.trans (mul_lt_of_lt_one_left (sub_pos.mpr h)
      ((p.g_bounds hs).2.trans (p.cold_bounds hs).2))

/-- The competitor x may vanish. The tangent is evaluated at the positive
interpolated flow, so both strict inequalities still apply in that case. -/
theorem protect_mix (p : UnitHX) {w x α : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (ha : 0 < α) (ha1 : α < 1) (hne : x ≠ w) :
    α*p.Q w + (1-α)*p.Q x < p.Q (α*w + (1-α)*x) := by
  let t := α*w + (1-α)*x
  have hb := sub_pos.mpr ha1
  have ht : 0 < t := add_pos_of_pos_of_nonneg (mul_pos ha hw) (mul_nonneg hb.le hx)
  have hwt : w ≠ t := by
    intro h
    apply mul_ne_zero hb.ne' (sub_ne_zero.mpr hne)
    unfold t at h
    linarith only [h]
  have hxt : x ≠ t := by
    intro h
    apply mul_ne_zero ha.ne' (sub_ne_zero.mpr hne)
    unfold t at h
    linarith only [h]
  have h₁ := mul_lt_mul_of_pos_left (p.tangent ht hw.le hwt) ha
  have h₂ := mul_lt_mul_of_pos_left (p.tangent ht hx hxt) hb
  unfold t at h₁ h₂
  linarith only [h₁, h₂]

/-- Fill the shortfall by restoring the same fraction of every decrease.
The upper endpoint never exceeds the greater of the trial and nominal flows. -/
theorem protect_balance {ι : Type*} [Fintype ι] (w z : ι → ℝ)
    (hz : (∑ i, z i) ≤ ∑ i, w i) :
    ∃ y : ι → ℝ, (∑ i, y i) = ∑ i, w i ∧ ∀ i, z i ≤ y i ∧ y i ≤ max (z i) (w i) := by
  rcases hz.eq_or_lt with he | hlt
  · exact ⟨z, he, fun i => ⟨le_rfl, le_max_left _ _⟩⟩
  let d := fun i => max (z i) (w i) - z i
  have hd (i : ι) : 0 ≤ d i := sub_nonneg.mpr (le_max_left _ _)
  have hsum : (∑ i, w i) - (∑ i, z i) ≤ ∑ i, d i := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun i _ => sub_le_sub (le_max_right _ _) le_rfl
  have hp := (sub_pos.mpr hlt).trans_le hsum
  let a := ((∑ i, w i) - (∑ i, z i)) / (∑ i, d i)
  have ha : 0 < a := div_pos (sub_pos.mpr hlt) hp
  have hu : a ≤ 1 := (div_le_one hp).mpr hsum
  refine ⟨fun i => z i + a*d i, ?_, fun i => ⟨le_add_of_nonneg_right
    (mul_nonneg ha.le (hd i)), ?_⟩⟩
  · rw [sum_add_distrib, ← mul_sum]
    unfold a
    rw [div_mul_cancel₀ _ hp.ne', add_sub_cancel]
  · have h := mul_le_of_le_one_left (hd i) hu
    exact (add_le_add_left h (z i)).trans_eq (add_sub_cancel _ _)

def protectCap (p : UnitHX) (w x α : ℝ) : ℝ :=
  let v := equalFlow p (α*p.cold w)
  v - min ((v-w)/2) ((p.Q v - (α*p.Q w + (1-α)*p.Q x))/2)

/-- Leave a strictly positive margin below the temperature cap.
The bound on heat lost by this adjustment is smaller than its flow change. -/
theorem protect_cutoff (p : UnitHX) {w x α : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (ha : 0 < α) (ha1 : α < 1) :
    w < protectCap p w x α ∧ α*p.cold w < p.cold (protectCap p w x α) ∧
    α*p.Q w + (1-α)*p.Q x < p.Q (protectCap p w x α) := by
  let v := equalFlow p (α*p.cold w)
  let T := α*p.Q w + (1-α)*p.Q x
  have hc := p.cold_bounds hw
  have hl := mul_lt_of_lt_one_left hc.1 ha1
  have hm : α*p.cold w ∈ Ioo (0:ℝ) 1 := ⟨mul_pos ha hc.1, hl.trans hc.2⟩
  obtain ⟨hv, he⟩ := equal_flow_spec p hm
  have hwv : w < v := ((equal_cold_anti p).lt_iff_lt hv hw).mp (he.trans_lt hl)
  have hT : T < p.Q v := residual_guarantee p w v x α hw hwv hx ha ha1 he
  let δ := min ((v-w)/2) ((p.Q v-T)/2)
  have hd : 0 < δ := lt_min (half_pos (sub_pos.mpr hwv)) (half_pos (sub_pos.mpr hT))
  have hd₁ : δ ≤ (v-w)/2 := min_le_left _ _
  have hd₂ : δ ≤ (p.Q v-T)/2 := min_le_right _ _
  have h₁ : w < v-δ := by linarith only [hwv, hd₁]
  have h₂ : v-δ < v := sub_lt_self _ hd
  have hp := hw.trans h₁
  refine ⟨h₁, he.symm.trans_lt (p.cold_anti hp h₂), ?_⟩
  change T < p.Q (v-δ)
  have hh : p.Q v - p.Q (v-δ) < δ := by
    simpa only [sub_sub_cancel] using (protect_heat p hp h₂).2
  have hq := hh.trans (hd₂.trans_lt (half_lt_self (sub_pos.mpr hT)))
  exact (sub_lt_sub_iff_left _).mp hq

def protectTrial (p : UnitHX) (w x α : ℝ) : ℝ :=
  min (protectCap p w x α) (α*w + (1-α)*x)

/-- After capacity clipping, any increase of the trial flow up to the
larger of that flow and the reference preserves both inequalities. -/
theorem protect_branch (p : UnitHX) {w x y α : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (ha : 0 < α) (ha1 : α < 1) (hy : protectTrial p w x α ≤ y)
    (hu : y ≤ max (protectTrial p w x α) w) :
    0 < y ∧ α*p.cold w < p.cold y ∧ min w x ≤ y ∧ y ≤ max w x ∧
    α*p.Q w + (1-α)*p.Q x ≤ p.Q y ∧
    (x ≠ w → α*p.Q w + (1-α)*p.Q x < p.Q y) := by
  obtain ⟨h₁, h₂, h₃⟩ := protect_cutoff p hw hx ha ha1
  have hb := sub_pos.mpr ha1
  have hz : 0 < protectTrial p w x α :=
    lt_min (hw.trans h₁) (add_pos_of_pos_of_nonneg (mul_pos ha hw) (mul_nonneg hb.le hx))
  have hpos := hz.trans_le hy
  have hcap : y ≤ protectCap p w x α := hu.trans (max_le (min_le_left _ _) h₁.le)
  have hc : α*p.cold w < p.cold y :=
    h₂.trans_le ((equal_cold_anti p).antitoneOn hpos (hw.trans h₁) hcap)
  have hl : min w x ≤ y := by
    refine le_trans (le_min ((min_le_left _ _).trans h₁.le) ?_) hy
    linarith only [mul_le_mul_of_nonneg_left (min_le_left w x) ha.le,
      mul_le_mul_of_nonneg_left (min_le_right w x) hb.le]
  have hr : y ≤ max w x := by
    refine hu.trans (max_le ((min_le_right _ _).trans ?_) (le_max_left _ _))
    linarith only [mul_le_mul_of_nonneg_left (le_max_left w x) ha.le,
      mul_le_mul_of_nonneg_left (le_max_right w x) hb.le]
  refine ⟨hpos, hc, hl, hr, ?_⟩
  by_cases h : x = w
  · subst x
    have he : y = w := le_antisymm (by simpa using hr) (by simpa using hl)
    rw [he]
    exact ⟨by linarith only [], fun hne => False.elim (hne rfl)⟩
  have hq : p.Q (protectTrial p w x α) ≤ p.Q y := by
    rcases hy.eq_or_lt with he | ht
    · rw [he]
    exact (protect_heat p hz ht).1.le
  have ht : α*p.Q w + (1-α)*p.Q x < p.Q y := by
    apply lt_of_lt_of_le _ hq
    unfold protectTrial
    rcases min_choice (protectCap p w x α) (α*w + (1-α)*x) with he | he
    · rw [he]
      exact h₃
    · rw [he]
      exact protect_mix p hw hx ha ha1 h
  exact ⟨ht.le, fun _ => ht⟩

/-- Componentwise gain protection, without any common initial outlet,
unit-total convention, optimality of x, or restriction on branch closures in x. -/
theorem protect_each {ι : Type*} [Fintype ι] (P : ι → UnitHX)
    (w x : ι → ℝ) (α : ℝ) (hw : ∀ i, 0 < w i) (hf : feasible w x)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ y, feasible w y ∧ (∀ i, 0 < y i) ∧
      (∀ i, α*(P i).cold (w i) < (P i).cold (y i)) ∧
      (∀ i, min (w i) (x i) ≤ y i ∧ y i ≤ max (w i) (x i)) ∧
      (∀ i, α*(P i).Q (w i) + (1-α)*(P i).Q (x i) ≤ (P i).Q (y i)) ∧
      ∀ i, x i ≠ w i → α*(P i).Q (w i) + (1-α)*(P i).Q (x i) < (P i).Q (y i) := by
  let z := fun i => protectTrial (P i) (w i) (x i) α
  have hz : (∑ i, z i) ≤ ∑ i, w i := by
    calc
      _ ≤ ∑ i, (α*w i + (1-α)*x i) := sum_le_sum fun _ _ => min_le_right _ _
      _ = ∑ i, w i := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf.1]; ring
  obtain ⟨y, hs, hy⟩ := protect_balance w z hz
  have h (i : ι) := protect_branch (P i) (hw i) (hf.2 i) ha ha1 (hy i).1 (hy i).2
  exact ⟨y, ⟨hs, fun i => (h i).1.le⟩, fun i => (h i).1, fun i => (h i).2.1,
    fun i => ⟨(h i).2.2.1, (h i).2.2.2.1⟩, fun i => (h i).2.2.2.2.1,
    fun i => (h i).2.2.2.2.2⟩

/-- The same allocation works for every positive vector of heat prices. -/
theorem protect_weighted {ι : Type*} [Fintype ι] (P : ι → UnitHX)
    (w x : ι → ℝ) (α : ℝ) (hw : ∀ i, 0 < w i) (hf : feasible w x)
    (hne : x ≠ w) (ha : 0 < α) (ha1 : α < 1) :
    ∃ y, feasible w y ∧ (∀ i, 0 < y i) ∧
      (∀ i, α*(P i).cold (w i) < (P i).cold (y i)) ∧
      ∀ price : ι → ℝ, (∀ i, 0 < price i) →
        α*(∑ i, price i*(P i).Q (w i)) + (1-α)*(∑ i, price i*(P i).Q (x i)) <
          ∑ i, price i*(P i).Q (y i) := by
  obtain ⟨y, hy, hp, hc, _, hle, hlt⟩ := protect_each P w x α hw hf ha ha1
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine ⟨y, hy, hp, hc, ?_⟩
  intro price hprice
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  have he (i : ι) : α*(price i*(P i).Q (w i)) + (1-α)*(price i*(P i).Q (x i)) =
      price i*(α*(P i).Q (w i) + (1-α)*(P i).Q (x i)) := by ring
  simp_rw [he]
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hprice i).le)
    ⟨j, mem_univ _, mul_lt_mul_of_pos_left (hlt j hj) (hprice j)⟩

theorem protect_gain {ι : Type*} [Fintype ι] (P : ι → UnitHX)
    (w x : ι → ℝ) (α : ℝ) (hw : ∀ i, 0 < w i) (hf : feasible w x)
    (hne : x ≠ w) (ha : 0 < α) (ha1 : α < 1) :
    ∃ y, feasible w y ∧ (∀ i, 0 < y i) ∧
      (∀ i, α*(P i).cold (w i) ≤ (P i).cold (y i)) ∧
      α*total P w + (1-α)*total P x < total P y := by
  obtain ⟨y, hy, hp, hc, h⟩ := protect_weighted P w x α hw hf hne ha ha1
  refine ⟨y, hy, hp, fun i => (hc i).le, ?_⟩
  simpa only [total, one_mul] using h (fun _ => 1) (fun _ => one_pos)

end Outlet.Extreme

