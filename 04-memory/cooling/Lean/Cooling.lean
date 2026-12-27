import Envelope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Max

/-! A monotone bath is encoded by the probability law of the age of each
unit of cooling. The age has values in the nonnegative reals. -/
open MeasureTheory SpectralMemory
noncomputable section
namespace Cooling

abbrev Age := Set.Ici (0 : ℝ)
def kernel (a : ℝ) (s : Age) : ℝ := Real.exp (-a * s.val)
def lap (μ : Measure Age) (a : ℝ) : ℝ := ∫ s, kernel a s ∂μ
def gap (μ ν : Measure Age) (a : ℝ) : ℝ := lap μ a - lap ν a

lemma kernel_anti {a b : ℝ} (hab : a ≤ b) (s : Age) : kernel b s ≤ kernel a s :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) s.property)

lemma kernel_one {a : ℝ} (ha : 0 ≤ a) (s : Age) : kernel a s ≤ 1 := by
  simpa [kernel] using kernel_anti ha s

lemma integ (μ : Measure Age) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 ≤ a) :
    Integrable (kernel a) μ := by
  have hc : Continuous (kernel a) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < kernel a s from Real.exp_pos _)]
  exact kernel_one ha s

lemma lap_range (μ : Measure Age) [IsProbabilityMeasure μ] {l u a b D : ℝ}
    (hl : 0 ≤ l) (hla : l ≤ a) (hab : a ≤ b) (hbu : b ≤ u)
    (hD : ∀ s, kernel l s - kernel u s ≤ D) :
    0 ≤ lap μ a - lap μ b ∧ lap μ a - lap μ b ≤ D := by
  have ha := integ μ (hl.trans hla)
  have hb := integ μ ((hl.trans hla).trans hab)
  refine ⟨sub_nonneg.mpr (integral_mono hb ha (kernel_anti hab)), ?_⟩
  unfold lap
  rw [← integral_sub ha hb]
  calc
    _ ≤ ∫ _ : Age, D ∂μ := integral_mono (ha.sub hb) (integrable_const D) (fun s =>
      (sub_le_sub (kernel_anti hla s) (kernel_anti hbu s)).trans (hD s))
    _ = D := by simp [integral_const]

variable (μ ν : Measure Age) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
theorem oscillation {l u a b D : ℝ} (hl : 0 ≤ l)
    (hla : l ≤ a) (hau : a ≤ u) (hlb : l ≤ b) (hbu : b ≤ u)
    (hD : ∀ s, kernel l s - kernel u s ≤ D) :
    gap μ ν a - gap μ ν b ≤ D := by
  unfold gap
  rcases le_total a b with h|h
  · linarith only [(lap_range μ hl hla h hbu hD).2, (lap_range ν hl hla h hbu hD).1]
  · linarith only [(lap_range ν hl hlb h hau hD).2, (lap_range μ hl hlb h hau hD).1]

def factor (x y : ℝ) := (Real.sqrt (1+x)-Real.sqrt (1+y)) /
  (Real.sqrt (1+x)+Real.sqrt (1+y))

theorem bound_factor {A B x y D : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hw : A+B ≤ D) :
    bound A B x y ≤ D * factor x y := by
  let X := Real.sqrt (1+x)
  let Y := Real.sqrt (1+y)
  have hx := hy.trans hyx
  have hX : 0 < X := Real.sqrt_pos.mpr (by linarith)
  have hY : 0 < Y := Real.sqrt_pos.mpr (by linarith)
  have he : X^2 = 1+x := Real.sq_sqrt (by linarith)
  have hf : Y^2 = 1+y := Real.sq_sqrt (by linarith)
  have hsub : 0 ≤ X-Y := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hd : 0 < A*(1+x)+B*(1+y) :=
    add_pos (mul_pos ha (by linarith)) (mul_pos hb (by linarith))
  calc
    bound A B x y ≤ (A+B) * ((X-Y)/(X+Y)) := by
      unfold bound
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hd (add_pos hX hY)).mpr
      rw [show x-y = (X-Y)*(X+Y) by nlinarith only [he,hf], ← he, ← hf]
      linarith only [mul_nonneg hsub (sq_nonneg (A*X-B*Y))]
    _ ≤ D * factor x y :=
      mul_le_mul_of_nonneg_right hw (div_nonneg hsub (add_pos hX hY).le)

theorem factor_strict {x y : ℝ} (hy : 0 < y) (hx : x ≤ 1) :
    factor x y < (Real.sqrt 2 - 1)^2 := by
  let U := Real.sqrt 2
  let X := Real.sqrt (1+x)
  let Y := Real.sqrt (1+y)
  have hu : 0 < U := Real.sqrt_pos.mpr (by norm_num)
  have he : U^2 = 2 := Real.sq_sqrt (by norm_num)
  have hx' : X ≤ U := Real.sqrt_le_sqrt (by linarith)
  have hy' : 1 < Y := by
    have hm : 1 ≤ Y := Real.one_le_sqrt.mpr (by linarith)
    have e : Y^2 = 1+y := Real.sq_sqrt (by linarith)
    exact lt_of_le_of_ne hm (by intro h; rw [← h] at e; linarith)
  have hpos : 0 < X+Y := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by linarith)
  change (X-Y)/(X+Y) < (U-1)^2
  have hh : (U-1)^2 = (U-1)/(U+1) := by
    apply (eq_div_iff (by linarith : U+1 ≠ 0)).mpr
    linarith only [he, congrArg (fun z : ℝ => z*U) he]
  rw [hh]
  apply (div_lt_div_iff₀ hpos (by linarith : 0 < U+1)).mpr
  linarith only [hx', mul_lt_mul_of_pos_left hy' hu]

variable {ι : Type*} [Fintype ι] [Nonempty ι]
def margin (p r : ι → ℝ) (t : Age) := min (∑ i, p i * gap μ ν (r i))
  (-(∑ i, p i * (gap μ ν (r i) * kernel (r i) t)))

theorem band {l u D : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hd : 0 ≤ D)
    (hD : ∀ s, kernel l s - kernel u s ≤ D)
    {p r : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hlr : ∀ i, l ≤ r i) (hru : ∀ i, r i ≤ u) (t : Age) :
    margin μ ν p r t ≤ D * factor (kernel l t) (kernel u t) := by
  let z := fun i => gap μ ν (r i)
  have hx : 0 < kernel l t := Real.exp_pos _
  have hy : 0 < kernel u t := Real.exp_pos _
  have hyx := kernel_anti hlu t
  have nonneg : 0 ≤ D * factor (kernel l t) (kernel u t) :=
    mul_nonneg hd (div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ z Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  have low : ∀ k, z i ≤ z k := fun k => hi k (Finset.mem_univ k)
  have up : ∀ k, z k ≤ z j := fun k => hj k (Finset.mem_univ k)
  unfold margin
  by_cases ha : 0 < -z i
  · by_cases hb : 0 < z j
    · have hw : -z i + z j ≤ D := by
        rw [add_comm, ← sub_eq_add_neg]
        exact oscillation μ ν hl (hlr j) (hru j) (hlr i) (hru i) hD
      exact le_trans (finite_bound (z := z) (r := fun k => kernel (r k) t) hp hs ha hb
        hx.le hy.le (by simpa only [neg_neg] using low) up
        (fun k => kernel_anti (hru k) t) (fun k => kernel_anti (hlr k) t))
        (bound_factor ha hb hy.le hyx hw)
    · apply le_trans (min_le_left _ _) (le_trans _ nonneg)
      exact Finset.sum_nonpos fun k _ =>
        mul_nonpos_of_nonneg_of_nonpos (hp k) ((up k).trans (not_lt.mp hb))
  · apply le_trans (min_le_right _ _) (le_trans (neg_nonpos.mpr _) nonneg)
    have hi' : 0 ≤ z i := by linarith only [ha]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k)
      (mul_nonneg (hi'.trans (low k)) (Real.exp_pos _).le)

theorem strict_limit {p r : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : ∀ i, 0 ≤ r i) (t : Age) :
    margin μ ν p r t < (Real.sqrt 2 - 1)^2 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have hD : ∀ s, kernel 0 s - kernel (r j) s ≤ 1 := by
    intro s
    exact (sub_le_self _ (Real.exp_pos _).le).trans (kernel_one le_rfl s)
  have h := band μ ν le_rfl (hr j) zero_le_one hD hp hs hr
    (fun i => hj i (Finset.mem_univ i)) t
  rw [one_mul] at h
  exact lt_of_le_of_lt h (factor_strict (Real.exp_pos _) (kernel_one le_rfl t))

/-- If the slow and fast responses exhaust D and A X = B Y, both
inequalities in the rectangle envelope can be tight at once. -/
theorem balanced_split {A B x y D : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : A+B = D)
    (heq : A * Real.sqrt (1+x) = B * Real.sqrt (1+y)) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      p*(-A) + (1-p)*B = D * factor x y ∧
      -(p*((-A)*x) + (1-p)*(B*y)) = D * factor x y := by
  obtain ⟨q,hq,hq',h₁,h₂⟩ := attain ha hb hx hy
  refine ⟨q,hq,hq',?_⟩
  rw [h₁,h₂, and_self, ← hw]
  let X := Real.sqrt (1+x)
  let Y := Real.sqrt (1+y)
  have hX : 0 < X := Real.sqrt_pos.mpr (by linarith)
  have hY : 0 < Y := Real.sqrt_pos.mpr (by linarith)
  have he : X^2 = 1+x := Real.sq_sqrt (by linarith)
  have hf : Y^2 = 1+y := Real.sq_sqrt (by linarith)
  have hd : 0 < A*(1+x)+B*(1+y) :=
    add_pos (mul_pos ha (by linarith)) (mul_pos hb (by linarith))
  change bound A B x y = (A+B) * ((X-Y)/(X+Y))
  unfold bound
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hd.ne' (add_pos hX hY).ne').mpr
  rw [show x-y = (X-Y)*(X+Y) by nlinarith only [he,hf], ← he, ← hf]
  have hz : (X-Y) * (A*X-B*Y)^2 = 0 := by rw [sub_eq_zero.mpr heq]; ring
  linarith only [hz]

/-- Complement both speeds and exchange bath labels. -/
theorem complement {P a b : ℝ} (hP : 1 < P) (ha : 0 ≤ a) (ha' : a ≤ P)
    (hb : 0 ≤ b) (hb' : b ≤ P) :
    0 ≤ (P-b)/(P-1) ∧ (P-b)/(P-1) ≤ P/(P-1) ∧
    0 ≤ (P-a)/(P-1) ∧ (P-a)/(P-1) ≤ P/(P-1) ∧
    (P-1)*((P-b)/(P-1) - (P-a)/(P-1)) = a-b := by
  have h := sub_pos.mpr hP
  refine ⟨div_nonneg (sub_nonneg.mpr hb') h.le,
    div_le_div_of_nonneg_right (sub_le_self _ hb) h.le,
    div_nonneg (sub_nonneg.mpr ha') h.le,
    div_le_div_of_nonneg_right (sub_le_self _ ha) h.le, ?_⟩
  rw [← sub_div, mul_div_cancel₀ _ h.ne']
  ring

#print axioms balanced_split
#print axioms complement
#print axioms oscillation
#print axioms bound_factor
#print axioms factor_strict
#print axioms band
#print axioms strict_limit
end Cooling
