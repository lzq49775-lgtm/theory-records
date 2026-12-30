import FixProduct

/-! A whole independent color class enters the expected moments affinely. -/
open Finset
namespace Fixing
variable {E I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def Alone (C R : Finset I) := ∀ i ∈ C, i ∈ R → ∀ j ∈ C, j ∈ R → i = j

def slope (p : I → A → ℚ) (f : (I → A) → ℚ) (R : Finset I) (i : I) (a : A) :=
  if i ∈ R then coeff p f i a else 0

variable {C R : Finset I} {p q : I → A → ℚ} {f : (I → A) → ℚ}

theorem affine (hp : Good p) (hq : Good q) (hf : Reads f R) (hc : Alone C R)
    (hout : ∀ i, i ∉ C → q i = p i) :
    avg q f - avg p f =
      ∑ i ∈ C, ∑ a, (q i a - p i a) * slope p f R i a := by
  by_cases hex : ∃ i ∈ C, i ∈ R
  · obtain ⟨i,hi,hir⟩ := hex
    let t (j : I) := if j = i then q j else p j
    have ht : Good t := by
      constructor
      · intro j a
        unfold t
        split
        · exact hq.pos _ _
        exact hp.pos _ _
      intro j
      unfold t
      by_cases hj : j = i <;> simp [hj,hp.norm,hq.norm]
    have ha : avg q f = avg t f := by
      apply agree hq ht hf
      intro j hj
      by_cases hji : j = i
      · simp [t,hji]
      have hjc : j ∉ C := fun h => hji (hc j h hj i hi hir)
      simp [t,hji,hout j hjc]
    rw [ha,avg_linear (p := p) t f i (fun j hj => by simp [t,hj]),
        avg_linear (p := p) p f i (fun _ _ => rfl),← sum_sub_distrib]
    symm
    rw [sum_eq_single_of_mem i hi]
    · exact sum_congr rfl fun a _ => by simp [slope,hir,t,sub_mul]
    intro j hj hji
    have hjr : j ∉ R := fun h => hji (hc j hj h i hi hir)
    simp [slope,hjr]
  have he (i : I) (hi : i ∈ R) : q i = p i :=
    hout i (fun h => hex ⟨i,h,hi⟩)
  rw [agree hq hp hf he,sub_self]
  symm
  exact sum_eq_zero fun i hi => by
    have h : i ∉ R := fun h => hex ⟨i,hi,h⟩
    simp [slope,h]

def moment (p : I → A → ℚ) (s : Finset E) (F : E → (I → A) → ℚ) (w : E → ℚ) :=
  ∑ e ∈ s, avg p (F e) * w e

def table (p : I → A → ℚ) (s : Finset E) (F : E → (I → A) → ℚ)
    (read : E → Finset I) (w : E → ℚ) (i : I) (a : A) :=
  ∑ e ∈ s, slope p (F e) (read e) i a * w e

theorem linearize (hp : Good p) (hq : Good q) (s : Finset E) (F : E → (I → A) → ℚ)
    (read : E → Finset I) (w : E → ℚ) (hR : ∀ e ∈ s, Reads (F e) (read e))
    (hc : ∀ e ∈ s, Alone C (read e)) (hout : ∀ i, i ∉ C → q i = p i) :
    moment q s F w - moment p s F w =
    (∑ i ∈ C, ∑ a, q i a * table p s F read w i a) -
      ∑ i ∈ C, ∑ a, p i a * table p s F read w i a := by
  unfold moment table
  simp only [← sum_sub_distrib,← sub_mul,mul_sum]
  calc
    _ = ∑ e ∈ s, ∑ i ∈ C, ∑ a, (q i a - p i a) * (slope p (F e) (read e) i a * w e) := by
      refine sum_congr rfl fun e he => ?_
      rw [affine hp hq (hR e he) (hc e he) hout]
      simp only [sum_mul, mul_assoc]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm

end Fixing
