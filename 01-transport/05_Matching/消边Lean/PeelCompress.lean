import PeelRank

/-! Rational, nonnegative support compression by deleting one dependent column at a time. -/
open Finset
namespace Peel
variable {I J : Type} [DecidableEq I] {s : Finset I} {A : I → J → ℚ}

theorem direction (h : ¬ LinearIndependent ℚ (fun i : ↥s => A i)) :
    ∃ u : I → ℚ, (∃ i ∈ s, 0 < u i) ∧ ∀ j, ∑ i ∈ s, u i * A i j = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  push_neg at h
  obtain ⟨g,hg,i,hi⟩ := h
  let v (a : I) := if ha : a ∈ s then g ⟨a,ha⟩ else 0
  have hv (j : J) : ∑ a ∈ s, v a * A a j = 0 := by
    rw [← sum_attach, attach_eq_univ]
    simpa [sum_apply,v] using congrFun hg j
  have he : v i = g i := by simp [v,i.property]
  rcases lt_or_gt_of_ne hi with hn | hp
  · exact ⟨fun a => -v a,⟨i,i.property,by simpa [he] using hn⟩,
      fun j => by simp only [neg_mul, sum_neg_distrib, hv, neg_zero]⟩
  exact ⟨v,⟨i,i.property,he.symm ▸ hp⟩,hv⟩

theorem delete_column {x : I → ℚ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (h : ¬ LinearIndependent ℚ (fun i : ↥s => A i)) :
    ∃ i ∈ s, ∃ y : I → ℚ, (∀ a ∈ s.erase i, 0 ≤ y a) ∧
      ∀ j, ∑ a ∈ s.erase i, y a * A a j = ∑ a ∈ s, x a * A a j := by
  obtain ⟨u,⟨i,hi,hu⟩,hz⟩ := direction h
  obtain ⟨p,hp,hmin⟩ := exists_min_image (s.filter fun a => 0 < u a) (fun a => x a / u a)
    ⟨i,mem_filter.mpr ⟨hi,hu⟩⟩
  obtain ⟨hp,hpos⟩ := mem_filter.mp hp
  let t := x p / u p
  let y (a : I) := x a - t * u a
  have ht : 0 ≤ t := div_nonneg (hx p hp) hpos.le
  have hy : y p = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hpos.ne').symm
  refine ⟨p,hp,y,?_,?_⟩
  · intro a ha
    have has := (mem_erase.mp ha).2
    apply sub_nonneg.mpr
    by_cases hpos' : 0 < u a
    · exact (le_div_iff₀ hpos').mp (hmin a (mem_filter.mpr ⟨has,hpos'⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hpos')).trans (hx a has)
  intro j
  have her := sum_erase_add s (fun a => y a * A a j) hp
  simp only [hy,zero_mul,add_zero] at her
  rw [her]
  simp only [y, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]

/-- Finite conic elimination over rationals, by strict induction on the support. -/
theorem basis_compress (A : I → J → ℚ) (s : Finset I) (x : I → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∃ t ⊆ s, ∃ y : I → ℚ, (∀ i ∈ t, 0 ≤ y i) ∧
      (∀ j, ∑ i ∈ t, y i * A i j = ∑ i ∈ s, x i * A i j) ∧
      LinearIndependent ℚ (fun i : ↥t => A i) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases h : LinearIndependent ℚ (fun i : ↥s => A i)
    · exact ⟨s,Subset.rfl,x,hx,fun _ => rfl,h⟩
    obtain ⟨p,hp,y,hy,he⟩ := delete_column hx h
    obtain ⟨t,ht,z,hz,hz',hli⟩ := ih (s.erase p) (erase_ssubset hp) y hy
    exact ⟨t,Subset.trans ht (erase_subset _ _),z,hz,fun j => (hz' j).trans (he j),hli⟩

end Peel
