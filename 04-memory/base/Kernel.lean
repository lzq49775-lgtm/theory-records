import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positivity and the kernel-ratio order for a finite nonnegative
mixture of exponential relaxation modes. No ordering of the modes is needed. -/

namespace SpectralMemory

variable {ι : Type*} [Fintype ι]

/-- The memory kernel of the finite mixture. -/
noncomputable def kernel (p rate : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i, p i * rate i * Real.exp (-rate i * s)

theorem kernel_pos {p rate : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 < rate i) (hsum : ∑ i, p i = 1) (s : ℝ) :
    0 < kernel p rate s := by
  obtain ⟨i, hi, hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, p i ≠ 0 by rw [hsum]; exact one_ne_zero)
  apply Finset.sum_pos'
  · exact fun j _ => mul_nonneg (mul_nonneg (hp j) (hr j).le) (Real.exp_pos _).le
  · exact ⟨i, hi, mul_pos (mul_pos (lt_of_le_of_ne (hp i) (Ne.symm hpi)) (hr i))
      (Real.exp_pos _)⟩

private theorem covariance_nonneg (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hfg : ∀ i j, 0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i, w i * f i) * (∑ i, w i * g i) ≤
      (∑ i, w i * f i * g i) * (∑ i, w i) := by
  have h : 0 ≤ ∑ i, ∑ j, (w i * f i * g i * w j - w i * f i * (w j * g j)
      - w i * g i * (w j * f j) + w i * (w j * f j * g j)) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact (mul_nonneg (mul_nonneg (hw i) (hw j)) (hfg i j)).trans_eq (by ring)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith

/-- The ratio g(s+t)/g(s) is nondecreasing in the age s, in cross-multiplied form. -/
theorem kernel_cross {p rate : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 ≤ rate i) {s u t : ℝ} (hsu : s ≤ u) (ht : 0 ≤ t) :
    kernel p rate (s+t) * kernel p rate u ≤
      kernel p rate (u+t) * kernel p rate s := by
  let w := fun i => p i * rate i * Real.exp (-rate i * s)
  let f := fun i => Real.exp (-rate i * t)
  let g := fun i => Real.exp (-rate i * (u-s))
  have hw (i) : 0 ≤ w i := mul_nonneg (mul_nonneg (hp i) (hr i)) (Real.exp_pos _).le
  have hord {i j} (hij : rate i ≤ rate j) : f j ≤ f i ∧ g j ≤ g i :=
    ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hij) ht),
     Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hij) (sub_nonneg.mpr hsu))⟩
  have hfg (i j) : 0 ≤ (f i - f j) * (g i - g j) := by
    rcases le_total (rate i) (rate j) with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hord hij).1) (sub_nonneg.mpr (hord hij).2)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hord hji).1)
        (sub_nonpos.mpr (hord hji).2)
  have hf : kernel p rate (s+t) = ∑ i, w i * f i := by
    unfold kernel w f
    simp only [mul_add, Real.exp_add, mul_assoc]
  have hg : kernel p rate u = ∑ i, w i * g i := by
    unfold kernel w g
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc (p i * rate i), ← Real.exp_add,
      show -rate i * s + -rate i * (u-s) = -rate i * u by ring]
  have hfg' : kernel p rate (u+t) = ∑ i, w i * f i * g i := by
    unfold kernel w f g
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc (p i * rate i), ← Real.exp_add, mul_assoc (p i * rate i),
      ← Real.exp_add, show -rate i * s + -rate i * t + -rate i * (u-s) =
        -rate i * (u+t) by ring]
  rw [hf, hg, hfg']
  exact covariance_nonneg w f g hw hfg

theorem kernel_ratio_monotone {p rate : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 < rate i) (hsum : ∑ i, p i = 1) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (fun s => kernel p rate (s+t) / kernel p rate s) := by
  intro s u hsu
  exact (div_le_div_iff₀ (kernel_pos hp hr hsum s) (kernel_pos hp hr hsum u)).mpr
    (kernel_cross hp (fun i => (hr i).le) hsu ht)

#print axioms kernel_ratio_monotone

end SpectralMemory
