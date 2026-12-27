import FloorShare

/-! Rebalance a capped split with a heat guarantee independent of the cap rule. -/
noncomputable section
namespace Outlet.Extreme
open Finset

/-- One feasible positive split works simultaneously for every positive price vector. -/
theorem fixed_rebalance_weighted {ι : Type*} [Fintype ι] (P : ι → UnitHX)
    (w x v : ι → ℝ) (c : ℝ) (hw : ∀ i, 0 < w i) (hf : feasible w x)
    (hne : x ≠ w) (hc : 0 < c) (hc1 : c < 1) (hv : ∀ i, w i < v i)
    (hQ : ∀ i, (1-c)*(P i).Q (w i) + c*(P i).Q (x i) < (P i).Q (v i)) :
    ∃ y, feasible w y ∧ (∀ i, 0 < y i) ∧ (∀ i, y i ≤ v i) ∧
      ∀ price : ι → ℝ, (∀ i, 0 < price i) →
        (1-c)*(∑ i, price i*(P i).Q (w i)) + c*(∑ i, price i*(P i).Q (x i)) <
          ∑ i, price i*(P i).Q (y i) := by
  let z := fun i => min (v i) ((1-c)*w i + c*x i)
  have ha := sub_pos.mpr hc1
  have hz (i : ι) : 0 < z i := lt_min ((hw i).trans (hv i))
    (add_pos_of_pos_of_nonneg (mul_pos ha (hw i)) (mul_nonneg hc.le (hf.2 i)))
  have hsum : (∑ i, z i) ≤ ∑ i, w i := by
    calc
      _ ≤ ∑ i, ((1-c)*w i + c*x i) := sum_le_sum fun _ _ => min_le_right _ _
      _ = ∑ i, w i := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf.1]; ring
  obtain ⟨y, hs, hy⟩ := protect_balance w z hsum
  have hp i := (hz i).trans_le (hy i).1
  have hu i : y i ≤ v i := (hy i).2.trans (max_le (min_le_left _ _) (hv i).le)
  let T := fun i => (1-c)*(P i).Q (w i) + c*(P i).Q (x i)
  have h i : T i ≤ (P i).Q (y i) ∧ (x i ≠ w i → T i < (P i).Q (y i)) := by
    have hzy : (P i).Q (z i) ≤ (P i).Q (y i) := by
      rcases (hy i).1.eq_or_lt with he | hl
      · rw [he]
      exact (protect_heat (P i) (hz i) hl).1.le
    suffices h : T i ≤ (P i).Q (z i) ∧ (x i ≠ w i → T i < (P i).Q (z i)) from
      ⟨h.1.trans hzy, fun hi => (h.2 hi).trans_le hzy⟩
    unfold T z
    rcases min_choice (v i) ((1-c)*w i + c*x i) with he | he
    · rw [he]
      exact ⟨(hQ i).le, fun _ => hQ i⟩
    rw [he]
    by_cases hi : x i = w i
    · rw [hi, show (1-c)*w i + c*w i = w i by ring]
      exact ⟨by linarith only [], fun hn => False.elim (hn rfl)⟩
    have ht := protect_mix (P i) (hw i) (hf.2 i) ha (sub_lt_self _ hc) hi
    rw [sub_sub_cancel] at ht
    exact ⟨ht.le, fun _ => ht⟩
  refine ⟨y, ⟨hs, fun i => (hp i).le⟩, hp, hu, ?_⟩
  intro price hprice
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  calc
    _ = ∑ i, price i*T i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold T; ring
    _ < _ := sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).1 (hprice i).le)
      ⟨j, mem_univ _, mul_lt_mul_of_pos_left ((h j).2 hj) (hprice j)⟩

theorem fixed_rebalance {ι : Type*} [Fintype ι] (P : ι → UnitHX)
    (w x v : ι → ℝ) (c : ℝ) (hw : ∀ i, 0 < w i) (hf : feasible w x)
    (hne : x ≠ w) (hc : 0 < c) (hc1 : c < 1) (hv : ∀ i, w i < v i)
    (hQ : ∀ i, (1-c)*(P i).Q (w i) + c*(P i).Q (x i) < (P i).Q (v i)) :
    ∃ y, feasible w y ∧ (∀ i, 0 < y i) ∧ (∀ i, y i ≤ v i) ∧
      (1-c)*total P w + c*total P x < total P y := by
  obtain ⟨y, hy, hp, hu, h⟩ := fixed_rebalance_weighted P w x v c hw hf hne hc hc1 hv hQ
  exact ⟨y, hy, hp, hu, by simpa only [total, one_mul] using h (fun _ => 1) (fun _ => one_pos)⟩

end Outlet.Extreme
