import FixProduct
import PeelCompress

/-! A single color class has one normalization per variable and r moments. -/
open Finset
namespace Fixing
variable {I A : Type} [Fintype A] [DecidableEq I] [DecidableEq A] {r : ℕ}

def PureAt (p : I → A → ℚ) (i : I) := ∃ a, ∀ b, p i b ≠ 0 → b = a

def augmented (C : Finset I) (w : Fin r → I → A → ℚ) (x : I × A) :
    (↥C ⊕ Fin r) → ℚ
  | Sum.inl i => if x.1 = i.val then 1 else 0
  | Sum.inr j => w j x.1 x.2

def edited (p : I → A → ℚ) (C : Finset I) (U : Finset (I × A)) (y : I × A → ℚ) (i : I) (a : A) :=
  if i ∈ C then if (i,a) ∈ U then y (i,a) else 0 else p i a

def fiber (U : Finset (I × A)) (i : I) := univ.filter fun a => (i,a) ∈ U

variable {p : I → A → ℚ} {C : Finset I} {U : Finset (I × A)} {y : I × A → ℚ}

theorem edited_sum (p : I → A → ℚ) (hU : U ⊆ C ×ˢ univ) (y : I × A → ℚ)
    (w : I × A → ℚ) :
    (∑ i ∈ C, ∑ a, edited p C U y i a * w (i,a)) = ∑ x ∈ U, y x * w x := by
  have hu : (C ×ˢ (univ : Finset A)).filter (fun x => x ∈ U) = U := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hU h,h⟩⟩
  conv_rhs => rw [← hu, sum_filter, sum_product]
  refine sum_congr rfl fun i hi => sum_congr rfl fun a _ => ?_
  simp [edited,hi]

omit [DecidableEq A] in
theorem mass_row (p : I → A → ℚ) (C : Finset I) (w : Fin r → I → A → ℚ) (i : ↥C) :
    (∑ j ∈ C, ∑ a, p j a * augmented C w (j,a) (Sum.inl i)) = ∑ a, p i a := by
  rw [sum_eq_single_of_mem i.val i.property]
  · simp [augmented]
  intro j _ h
  simp [augmented,h]

theorem total_fibers (hU : U ⊆ C ×ˢ univ) : ∑ i ∈ C, (fiber U i).card = U.card := by
  have hu : (C ×ˢ (univ : Finset A)).filter (fun x => x ∈ U) = U := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hU h,h⟩⟩
  conv_rhs => rw [← hu,card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  simp [fiber]

theorem sparse_fibers (hU : U ⊆ C ×ˢ univ) (hr : U.card ≤ C.card + r)
    (hq : Good (edited p C U y)) :
    ∃ B ⊆ C, B.card ≤ r ∧ ∀ i ∈ C, i ∉ B → PureAt (edited p C U y) i := by
  let B := C.filter fun i => 2 ≤ (fiber U i).card
  have hpos (i : I) (hi : i ∈ C) : 0 < (fiber U i).card := by
    by_contra! hn
    have he : fiber U i = ∅ := card_eq_zero.mp (by omega)
    have hz (a : A) : (i,a) ∉ U := by
      intro ha
      have hm : a ∈ fiber U i := mem_filter.mpr ⟨mem_univ _,ha⟩
      simp [he] at hm
    have := hq.norm i
    simp [edited,hi,hz] at this
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · have hc : C.card + B.card ≤ U.card := by
      rw [← total_fibers hU]
      have hh : ∑ i ∈ C, (1 + if 2 ≤ (fiber U i).card then 1 else 0) ≤
          ∑ i ∈ C, (fiber U i).card := by
        refine sum_le_sum fun i hi => ?_
        have := hpos i hi
        split <;> omega
      simpa [sum_add_distrib,B] using hh
    omega
  intro i hi hn
  have hc : (fiber U i).card = 1 := by
    have hh : ¬ 2 ≤ (fiber U i).card := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    have := hpos i hi
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp hc
  refine ⟨a,fun b hb => ?_⟩
  have hmem : (i,b) ∈ U := by
    by_contra hh
    simp [edited,hi,hh] at hb
  have hf : b ∈ fiber U i := mem_filter.mpr ⟨mem_univ _,hmem⟩
  simpa [ha] using hf

theorem single_class (hp : Good p) (C : Finset I) (w : Fin r → I → A → ℚ) :
    ∃ q : I → A → ℚ, Good q ∧ (∀ i, i ∉ C → q i = p i) ∧
      (∀ j, ∑ i ∈ C, ∑ a, q i a * w j i a = ∑ i ∈ C, ∑ a, p i a * w j i a) ∧
      ∃ B ⊆ C, B.card ≤ r ∧ ∀ i ∈ C, i ∉ B → PureAt q i := by
  let x (v : I × A) := p v.1 v.2
  obtain ⟨U,hU,y,hy,he,hli⟩ := Peel.basis_compress (augmented C w) (C ×ˢ univ) x
    (fun v _ => hp.pos _ _)
  let q := edited p C U y
  have hr : U.card ≤ C.card + r := by
    have hc := hli.fintype_card_le_finrank
    rw [Module.finrank_pi] at hc
    simpa using hc
  have heq (j : ↥C ⊕ Fin r) :
      (∑ i ∈ C, ∑ a, q i a * augmented C w (i,a) j) =
      ∑ i ∈ C, ∑ a, p i a * augmented C w (i,a) j := by
    have h1 := edited_sum p hU y (fun v => augmented C w v j)
    have h2 := he j
    rw [sum_product] at h2
    exact h1.trans h2
  have hout (i : I) (hi : i ∉ C) : q i = p i := by funext a; simp [q,edited,hi]
  have hq : Good q := by
    constructor
    · intro i a
      simp only [q,edited]
      split_ifs with hi hu
      · exact hy _ hu
      · exact le_rfl
      exact hp.pos _ _
    intro i
    by_cases hi : i ∈ C
    · have h := heq (Sum.inl ⟨i,hi⟩)
      rw [mass_row,mass_row] at h
      exact h.trans (hp.norm i)
    rw [hout i hi,hp.norm]
  exact ⟨q,hq,hout,fun j => heq (Sum.inr j),sparse_fibers hU hr hq⟩

end Fixing
