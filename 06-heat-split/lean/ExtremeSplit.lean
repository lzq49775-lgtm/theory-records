import ExtremeTwo

/-! Proportional copies transfer two-branch comparisons to any fixed finite
number of branches >= 2. The copies have independent positive hardware. -/
noncomputable section
namespace Outlet.Extreme
open Finset

def replicateUnit (p : UnitHX) (a : ℝ) (ha : 0 < a) : UnitHX :=
  ⟨a*p.v, a*p.k, mul_pos ha p.hv, mul_pos ha p.hk⟩

theorem copy_cold (p : UnitHX) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (replicateUnit p a ha).cold (a*x) = p.cold x := by
  have he : (replicateUnit p a ha).a (a*x) = p.a x := by
    change a * p.k * (a*x)⁻¹ = p.k * x⁻¹
    rw [mul_inv, ← mul_assoc, mul_comm a p.k, mul_assoc p.k, mul_inv_cancel₀ ha.ne', mul_one]
  have hb : (replicateUnit p a ha).b = p.b := by
    exact mul_div_mul_left p.k p.v ha.ne'
  simp only [UnitHX.cold, UnitHX.odds, UnitHX.z, he, hb]

theorem copy_duty (p : UnitHX) (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (replicateUnit p a ha).Q (a*x) = a*p.Q x := by
  rw [UnitHX.Q, copy_cold, UnitHX.Q, mul_assoc]

theorem split_weights (ι : Type*) [Fintype ι] [Nontrivial ι] :
    ∃ (f : ι → Bool) (a : ι → ℝ), (∀ i, 0 < a i) ∧
      ∀ y : Bool → ℝ, (∑ i, a i * y (f i)) = ∑ b, y b := by
  classical
  obtain ⟨j,k,h⟩ := exists_pair_ne ι
  let S := (univ : Finset ι).erase j
  have hk : k ∈ S := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have hn := Finset.card_pos.mpr (show S.Nonempty from ⟨_,hk⟩)
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast hn
  let f := fun i : ι => decide (i = j)
  let a := fun i : ι => if i = j then (1:ℝ) else (S.card : ℝ)⁻¹
  refine ⟨f,a,?_,?_⟩
  · intro i
    dsimp [a]
    split
    · exact one_pos
    · exact inv_pos.mpr hm
  intro y
  have hsum : (∑ i ∈ S, a i * y (f i)) = y false := by
    calc
      _ = ∑ _i ∈ S, (S.card : ℝ)⁻¹ * y false := by
        apply sum_congr rfl
        intro i hi
        have hij := (mem_erase.mp hi).1
        simp [f,a,hij]
      _ = y false := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  rw [← add_sum_erase univ _ (mem_univ j), Fintype.sum_bool]
  change a j * y (f j) + (∑ i ∈ S, a i * y (f i)) = _
  rw [hsum]
  simp [a,f]

theorem finite_approach (ι : Type*) [Fintype ι] [Nontrivial ι]
    (r y : ℝ) (hr : 0 < r) (hr1 : r < 1) (hy : y < bound r) :
    ∃ (P : ι → UnitHX) (w x : ι → ℝ),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, (P i).cold (w i) = r) ∧ feasible w x ∧
      (∀ i, 0 < x i) ∧ y < total P x / total P w - 1 := by
  obtain ⟨P,w,x,hw,hs,hc,hf,hx,hm⟩ := two_approach r y hr hr1 hy
  obtain ⟨f,a,ha,hsum⟩ := split_weights ι
  let D := fun i => replicateUnit (P (f i)) (a i) (ha i)
  let lift := fun (z : Bool → ℝ) (i : ι) => a i * z (f i)
  have ht (z : Bool → ℝ) : total D (lift z) = total P z := by
    simp only [D,lift,total,copy_duty]
    exact hsum (fun j => (P j).Q (z j))
  have hp (i : ι) : 0 < lift x i := mul_pos (ha i) (hx _)
  refine ⟨D,lift w,lift x,fun i => mul_pos (ha i) (hw _),(hsum w).trans hs,?_,?_,hp,?_⟩
  · intro i
    exact (copy_cold (P (f i)) (a i) (ha i) (w (f i))).trans (hc (f i))
  · exact ⟨(hsum x).trans (hf.1.trans (hsum w).symm),fun i => (hp i).le⟩
  · rw [ht,ht]
    exact hm

end Outlet.Extreme
