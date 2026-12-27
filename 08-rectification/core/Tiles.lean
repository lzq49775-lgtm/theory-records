import Secants
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.MonotoneContinuity

/-! A finite closed cover suffices to pass from local to global two-field
inequalities.  Take the first and last points of a segment in the last tile.
The outer segments are covered by the remaining closed tiles.  The path
is straight in primitive coordinates, not in the temperature square. -/

namespace Diode.Cubic
noncomputable section
open Aux Set

def TileSafe (a d : ℤ) (W : Field) (S : Set Pair) :=
  ∀ m : Material, ∀ p ∈ S, ∀ q ∈ S, sec (law a d 63 m) W p.1 p.2 q.1 q.2

inductive Tiled (a d : ℤ) (W : Field) : Set Pair → Prop
  | init (p : Pair) : Tiled a d W {p}
  | put {R S : Set Pair} : Tiled a d W R → IsClosed S → TileSafe a d W S →
      Tiled a d W (R ∪ S)

variable {a d : ℤ} {W Z : Field} {R S : Set Pair}

theorem Tiled.closed (h : Tiled a d W R) : IsClosed R := by
  induction h with
  | init => exact isClosed_singleton
  | put h hs _ ih => exact ih.union hs

theorem Tiled.congr (h : Tiled a d W R) (eq : ∀ p ∈ R, Z p.1 p.2 = W p.1 p.2) :
    Tiled a d Z R := by
  induction h with
  | init => exact .init _
  | put h hs good ih =>
    apply Tiled.put (ih (fun p hp => eq p (Or.inl hp))) hs
    intro m p hp q hq
    unfold sec
    rw [eq p (Or.inr hp),eq q (Or.inr hq)]
    exact good m p hp q hq

theorem Tiled.along (h : Tiled a d W R) (P : ℝ → Pair) (hc : Continuous P) (w : ℝ → ℝ)
    (step : ∀ i j, i < j → (∀ m : Material, sec (law a d 63 m) W
      (P i).1 (P i).2 (P j).1 (P j).2) → w j ≤ w i)
    {u v : ℝ} (huv : u ≤ v) (cover : Icc u v ⊆ P ⁻¹' R) : w v ≤ w u := by
  induction h generalizing u v with
  | init p =>
    rcases huv.eq_or_lt with e|e
    · rw [e]
    · apply step u v e
      have i : P u = p := cover (left_mem_Icc.mpr huv)
      have j : P v = p := cover (right_mem_Icc.mpr huv)
      intro m
      simp [i,j,sec]
  | @put R S h hs good ih =>
    by_cases t : (Icc u v ∩ P ⁻¹' S).Nonempty
    · have cmp : IsCompact (Icc u v ∩ P ⁻¹' S) := isCompact_Icc.inter_right (hs.preimage hc)
      obtain ⟨x,hx⟩ := cmp.exists_isLeast t
      obtain ⟨y,hy⟩ := cmp.exists_isGreatest t
      have hx0 := hx.1.1.1
      have hy1 := hy.1.1.2
      have hxy : x ≤ y := hx.2 hy.1
      have h₁ : w x ≤ w u := by
        rcases hx0.eq_or_lt with e|e
        · rw [e]
        · apply ih hx0
          rw [← closure_Ico e.ne]
          apply closure_minimal _ (h.closed.preimage hc)
          intro t ht
          have ht' : t ∈ Icc u v := ⟨ht.1,ht.2.le.trans hx.1.1.2⟩
          exact (cover ht').resolve_right (fun s => (not_le.mpr ht.2) (hx.2 ⟨ht',s⟩))
      have h₂ : w y ≤ w x := by
        rcases hxy.eq_or_lt with e|e
        · rw [e]
        · exact step x y e (fun m => good m _ hx.1.2 _ hy.1.2)
      have h₃ : w v ≤ w y := by
        rcases hy1.eq_or_lt with e|e
        · rw [e]
        · apply ih hy1
          rw [← closure_Ioc e.ne]
          apply closure_minimal _ (h.closed.preimage hc)
          intro t ht
          have ht' : t ∈ Icc u v := ⟨hy.1.1.1.trans ht.1.le,ht.2⟩
          exact (cover ht').resolve_right (fun s => (not_le.mpr ht.1) (hy.2 ⟨ht',s⟩))
      exact h₃.trans (h₂.trans h₁)
    · apply ih huv
      intro x hx
      exact (cover hx).resolve_right (fun s => t ⟨x,hx,s⟩)

private theorem onto (had : (a : ℝ) ≤ d) (m : Material) :
    Function.Surjective (law a d 63 m) := by
  let K := law a d 63 m
  have diff {x y : ℝ} (h : x ≤ y) : y-x ≤ K y - K x := by
    cases m with
    | A => exact le_rfl
    | B => simp only [K,law]; linarith only [ramp_mono had h]
    | C => simp only [K,law]; linarith only [hp_mono (a:ℝ) h]
  intro t
  let l := min 0 (t-K 0)
  let r := max 0 (t-K 0)
  have pl : l ≤ 0 := min_le_left _ _
  have pr : 0 ≤ r := le_max_left _ _
  have h₁ : K l ≤ t := by linarith only [diff pl,show l ≤ t-K 0 from min_le_right _ _]
  have h₂ : t ≤ K r := by linarith only [diff pr,show t-K 0 ≤ r from le_max_right _ _]
  obtain ⟨x,_,e⟩ := intermediate_value_Icc (pl.trans pr)
    (continuous_law (a:ℝ) d 63 m).continuousOn (show t ∈ Icc (K l) (K r) from ⟨h₁,h₂⟩)
  exact ⟨x,e⟩

def square (N : ℤ) : Set Pair := Icc 0 (N:ℝ) ×ˢ Icc 0 (N:ℝ)

theorem Tiled.safe {N : ℤ} (h : Tiled a d W R) (had : a ≤ d) (cover : square N ⊆ R)
    (m : Material) : Safe (law a d 63 m) W 0 N 0 N := by
  intro x y X Y hx hx' hy hy' hX hX' hY hY'
  have ha : (a:ℝ) ≤ d := by exact_mod_cast had
  let K : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _
    (law_strict ha (by norm_num : (0:ℝ) ≤ 63) m) (onto ha m)
  let path (x X t : ℝ) := K.symm (K x + t*(K X-K x))
  have cont (x X : ℝ) : Continuous (path x X) :=
    K.symm.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))
  have ran (x X t : ℝ) (hx : x ∈ Icc 0 (N:ℝ)) (hX : X ∈ Icc 0 (N:ℝ)) (ht : t ∈ Icc 0 1) :
      path x X t ∈ Icc 0 (N:ℝ) := by
    constructor
    · apply K.le_iff_le.mp
      rw [show K (path x X t) = _ from K.apply_symm_apply _]
      linarith only [mul_le_mul_of_nonneg_left (K.monotone hx.1) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (K.monotone hX.1) ht.1]
    · apply K.le_iff_le.mp
      rw [show K (path x X t) = _ from K.apply_symm_apply _]
      linarith only [mul_le_mul_of_nonneg_left (K.monotone hx.2) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (K.monotone hX.2) ht.1]
  let P := fun t => (path x X t,path y Y t)
  let w := fun t => (K X-K x)*(W (P t).1 (P t).2).1+(K Y-K y)*(W (P t).1 (P t).2).2
  have result : w 1 ≤ w 0 := by
    apply h.along P ((cont x X).prodMk (cont y Y)) _ _ zero_le_one
    · intro t ht
      exact cover ⟨ran x X t ⟨hx,hx'⟩ ⟨hX,hX'⟩ ht,ran y Y t ⟨hy,hy'⟩ ⟨hY,hY'⟩ ht⟩
    · intro i j hij hh
      have inc (x X : ℝ) : K (path x X j) - K (path x X i) = (j-i)*(K X-K x) := by
        simp only [path,K.apply_symm_apply]
        ring
      have q : sec K W (P i).1 (P i).2 (P j).1 (P j).2 := hh m
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hij)
      unfold sec at q
      dsimp only [P] at q
      rw [inc,inc] at q
      dsimp only [w,P]
      linarith only [q]
  have h₀ (a b : ℝ) : path a b 0 = a := by simp [path]
  have h₁ (a b : ℝ) : path a b 1 = b := by simp [path]
  simp only [w,P,h₀,h₁] at result
  change sec K W x y X Y
  unfold sec
  linarith only [result]

end
end Diode.Cubic

