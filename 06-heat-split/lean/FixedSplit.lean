import FloorShare
import FloorPath

/-! Proportional copies preserve both attainable maximum duties. -/
noncomputable section
namespace Outlet.Extreme
open Finset

/-- A whole group of copies is dominated by its original unit at the group flow.
This includes the case in which all copies have been switched off. -/
theorem fixed_split_group {ι : Type*} (p : UnitHX) (S : Finset ι)
    (a x : ι → ℝ) (ha : ∀ i, 0 < a i) (hs : (∑ i ∈ S, a i) = 1)
    (hx : ∀ i, 0 ≤ x i) :
    (∑ i ∈ S, (replicateUnit p (a i) (ha i)).Q (x i)) ≤ p.Q (∑ i ∈ S, x i) := by
  let z := ∑ i ∈ S, x i
  have hz : 0 ≤ z := sum_nonneg fun i _ => hx i
  rcases hz.eq_or_lt with he | hp
  · have hzero := (sum_eq_zero_iff_of_nonneg (s := S) (fun i _ => hx i)).mp he.symm
    change _ ≤ p.Q z
    rw [← he, UnitHX.Q, zero_mul]
    exact (sum_eq_zero fun i hi => by rw [hzero i hi, UnitHX.Q, zero_mul]).le
  have h (i : ι) : (replicateUnit p (a i) (ha i)).Q (x i) ≤
      a i * p.Q z + p.g z * (x i - a i*z) := by
    have ht : p.Q (x i / a i) - p.Q z ≤ p.g z * (x i / a i - z) := by
      by_cases he : x i / a i = z
      · simp [he]
      exact (p.tangent hp (div_nonneg (hx i) (ha i).le) he).le
    have hh := mul_le_mul_of_nonneg_left ht (ha i).le
    rw [mul_sub, mul_left_comm (a i) (p.g z), mul_sub, mul_div_cancel₀ _ (ha i).ne'] at hh
    have hd := copy_duty p (a i) (ha i) (x i / a i)
    rw [mul_div_cancel₀ _ (ha i).ne'] at hd
    rw [hd]
    linarith only [hh]
  calc
    _ ≤ ∑ i ∈ S, (a i*p.Q z + p.g z*(x i - a i*z)) := sum_le_sum fun i _ => h i
    _ = p.Q z := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul, hs]
      simp [z]

/-- One split works for the unconstrained maximum and the maximum under
a common outlet floor, on any finite index type with at least two elements. -/
theorem fixed_split (ι : Type*) [Fintype ι] [Nontrivial ι]
    (P : Bool → UnitHX) (w : Bool → ℝ) {r m : ℝ}
    (hm : 0 < m) (hl : m < r) (hr1 : r < 1) (hw : ∀ i, 0 < w i)
    (hs : (∑ i, w i) = 1) (hc : ∀ i, (P i).cold (w i) = r) :
    ∃ (R : ι → UnitHX) (a : ι → ℝ), (∀ i, 0 < a i) ∧ (∑ i, a i) = 1 ∧
      (∀ i, (R i).cold (a i) = r) ∧ pathMaximum a R = pathMaximum w P ∧
      floorPathMax R a m = floorPathMax P w m := by
  obtain ⟨f, u, hu, hsums⟩ := split_weights ι
  let R := fun i => replicateUnit (P (f i)) (u i) (hu i)
  let lift := fun (z : Bool → ℝ) (i : ι) => u i * z (f i)
  let a := lift w
  have ha i : 0 < a i := mul_pos (hu i) (hw _)
  have hsa : (∑ i, a i) = 1 := (hsums w).trans hs
  have hca i : (R i).cold (a i) = r := (copy_cold _ _ (hu i) _).trans (hc (f i))
  have hfeas (z : Bool → ℝ) (hz : feasible w z) : feasible a (lift z) :=
    ⟨(hsums z).trans (hz.1.trans (hsums w).symm), fun i => mul_nonneg (hu i).le (hz.2 _)⟩
  have hduty (z : Bool → ℝ) : total R (lift z) = total P z := by
    simp only [R, lift, total, copy_duty]
    exact hsums (fun b => (P b).Q (z b))
  have hfloor (z : Bool → ℝ) (hz : respects P m z) : respects R m (lift z) := by
    intro i hi
    rw [show (R i).cold (lift z i) = (P (f i)).cold (z (f i)) from copy_cold _ _ (hu i) _]
    exact hz _ (pos_of_mul_pos_right hi (hu i).le)
  let G := fun b => univ.filter (fun i => f i = b)
  have hmass (b : Bool) : (∑ i ∈ G b, u i) = 1 := by
    simpa [G, sum_filter, mul_ite] using hsums (fun j => if j = b then 1 else 0)
  have merge (x : ι → ℝ) (hx : feasible a x) :
      ∃ z, feasible w z ∧ total R x ≤ total P z ∧ (respects R m x → respects P m z) := by
    let z := fun b => ∑ i ∈ G b, x i
    have hn b : 0 ≤ z b := sum_nonneg fun i _ => hx.2 i
    have hsum : (∑ b, z b) = ∑ b, w b :=
      (sum_fiberwise univ f x).trans (hx.1.trans (hsums w))
    have hQ (b : Bool) : (∑ i ∈ G b, (R i).Q (x i)) ≤ (P b).Q (z b) := by
      refine le_trans (le_of_eq ?_) (fixed_split_group (P b) (G b) u x hu (hmass b) hx.2)
      exact sum_congr rfl fun i hi => by unfold R; rw [(mem_filter.mp hi).2]
    refine ⟨z, ⟨hsum, hn⟩, ?_, ?_⟩
    · exact (sum_fiberwise univ f (fun i => (R i).Q (x i))).symm.trans_le
        (sum_le_sum fun b _ => hQ b)
    intro h
    apply (floor_path_respects P z m hn).mpr
    intro b
    unfold z
    rw [sum_mul]
    exact (sum_le_sum fun i _ => (floor_path_respects R x m hx.2).mp h i).trans (hQ b)
  obtain ⟨hPu, z, hz, hz'⟩ := path_maximum_attained w P hw hs
  obtain ⟨hRu, x, hx, hx'⟩ := path_maximum_attained a R ha hsa
  obtain ⟨hPf, t, ht, ht'⟩ := floor_path_attained P w hr1 hm hl.le hw hs hc
  obtain ⟨hRf, y, hy, hy'⟩ := floor_path_attained R a hr1 hm hl.le ha hsa hca
  refine ⟨R, a, ha, hsa, hca, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨v, hv, hq, _⟩ := merge x hx
    exact hx'.trans (hq.trans (hPu v hv))
  · exact hz'.trans ((hduty z).symm.trans_le (hRu _ (hfeas z hz)))
  · obtain ⟨v, hv, hq, hf⟩ := merge y hy.1
    exact hy'.trans (hq.trans (hPf v ⟨hv, hf hy.2⟩))
  · exact ht'.trans ((hduty t).symm.trans_le (hRf _ ⟨hfeas t ht.1, hfloor t ht.2⟩))

end Outlet.Extreme
