import FloorShare
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Inversion at prescribed cold outlet s. The coordinate t is the negative
log terminal-gap ratio, so h - t is positive for every real h. -/
noncomputable section
namespace Outlet.Extreme
open Adjust Real Set

def fixedForward (s t : ℝ) : ℝ := t + (s/(1-s))*L t

def fixedT (s h : ℝ) : ℝ := Function.invFun (fixedForward s) h

theorem fixedForward_diff (s t : ℝ) :
    HasDerivAt (fixedForward s) (1 + (s/(1-s))*gain t) t :=
  (hasDerivAt_id' t).add ((L_diff t).const_mul (s/(1-s)))

theorem fixedForward_mono {s : ℝ} (hs : s ∈ Ioo 0 1) : StrictMono (fixedForward s) :=
  fun _ _ h => add_lt_add h (mul_lt_mul_of_pos_left (limit_L_mono h)
    (div_pos hs.1 (sub_pos.mpr hs.2)))

/-- A finite bracket suffices. The lower test point is h minus the
positive forward increment evaluated at h itself. -/
theorem fixedForward_surj {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Function.Surjective (fixedForward s) := by
  intro h
  let a := s/(1-s)
  have ha : 0 < a := div_pos hs.1 (sub_pos.mpr hs.2)
  have hd : 0 < a * L h := mul_pos ha (div_pos one_pos (E_pos _))
  have hl := sub_lt_self h hd
  have h₁ : fixedForward s (h-a*L h) < h := by
    change h - a*L h + a*L (h-a*L h) < h
    linarith only [mul_lt_mul_of_pos_left (limit_L_mono hl) ha]
  have h₂ : h < fixedForward s h := lt_add_of_pos_right _ hd
  have hc : Continuous (fixedForward s) :=
    continuous_iff_continuousAt.mpr fun t => (fixedForward_diff s t).continuousAt
  obtain ⟨t, _, he⟩ := intermediate_value_Ioo hl.le hc.continuousOn
    (show h ∈ Ioo (fixedForward s (h-a*L h)) (fixedForward s h) from ⟨h₁, h₂⟩)
  exact ⟨t, he⟩

theorem fixedT_spec {s : ℝ} (hs : s ∈ Ioo 0 1) (h : ℝ) :
    fixedT s h < h ∧ h = fixedT s h + (s/(1-s))*L (fixedT s h) := by
  have he : fixedForward s (fixedT s h) = h :=
    Function.rightInverse_invFun (fixedForward_surj hs) h
  have hp : 0 < (s/(1-s))*L (fixedT s h) :=
    mul_pos (div_pos hs.1 (sub_pos.mpr hs.2)) (div_pos one_pos (E_pos _))
  exact ⟨(lt_add_of_pos_right _ hp).trans_eq he, he.symm⟩

theorem fixedT_unique {s h t : ℝ} (hs : s ∈ Ioo 0 1)
    (he : h = t + (s/(1-s))*L t) : fixedT s h = t :=
  (fixedForward_mono hs).injective ((fixedT_spec hs h).2.symm.trans he)

theorem fixedT_mono {s : ℝ} (hs : s ∈ Ioo 0 1) : StrictMono (fixedT s) := by
  intro a b hab
  apply (fixedForward_mono hs).lt_iff_lt.mp
  exact (fixedT_spec hs a).2.symm.trans_lt (hab.trans_eq (fixedT_spec hs b).2)

theorem fixedT_continuous {s : ℝ} (hs : s ∈ Ioo 0 1) : Continuous (fixedT s) :=
  (fixedT_mono hs).monotone.continuous_of_surjective
    (Function.invFun_surjective (fixedForward_mono hs).injective)

theorem fixedT_diff {s : ℝ} (hs : s ∈ Ioo 0 1) (h : ℝ) :
    HasDerivAt (fixedT s) (1/(1+(s/(1-s))*gain (fixedT s h))) h := by
  have hp : 0 < 1 + (s/(1-s))*gain (fixedT s h) :=
    add_pos one_pos (mul_pos (div_pos hs.1 (sub_pos.mpr hs.2)) (gain_bounds _).1)
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse (fixedT_continuous hs).continuousAt
    (fixedForward_diff s _) hp.ne'
    (Filter.Eventually.of_forall fun x => (fixedT_spec hs x).2.symm)

theorem fixedT_deriv_bounds {s : ℝ} (hs : s ∈ Ioo 0 1) (h : ℝ) :
    1-s < deriv (fixedT s) h ∧ deriv (fixedT s) h < 1 := by
  have hd := sub_pos.mpr hs.2
  have ha := div_pos hs.1 hd
  obtain ⟨hp, hu⟩ := gain_bounds (fixedT s h)
  have hn := add_pos one_pos (mul_pos ha hp)
  rw [(fixedT_diff hs h).deriv, lt_div_iff₀ hn, div_lt_one hn]
  constructor
  · rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
    linarith only [mul_lt_of_lt_one_right hs.1 hu]
  · exact lt_add_of_pos_right _ (mul_pos ha hp)

theorem fixedT_anti {s r : ℝ} (hs : s ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1)
    (hl : s < r) (h : ℝ) : fixedT r h < fixedT s h := by
  have ho : s/(1-s) < r/(1-r) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hs.2) (sub_pos.mpr hr.2)]
    linarith only [hl]
  have hp : 0 < L (fixedT s h) := div_pos one_pos (E_pos _)
  apply (fixedForward_mono hr).lt_iff_lt.mp
  exact (fixedT_spec hr h).2.symm.trans_lt ((fixedT_spec hs h).2.trans_lt
    (add_lt_add_left (mul_lt_mul_of_pos_right ho hp) _))

theorem fixedT_base {s : ℝ} (hs : s ∈ Ioo 0 1) : fixedT s 0 = -logRise s := by
  apply fixedT_unique hs
  rw [L, neg_neg, ← limit_odds hs.2, ← E_equation]
  field_simp [(E_pos (logRise s)).ne']

/-- Return to the original implicit equation in the positive variable h - t. -/
theorem fixedT_equation {s : ℝ} (hs : s ∈ Ioo 0 1) (h : ℝ) :
    (h - fixedT s h) * E (h - fixedT s h - h) = s/(1-s) := by
  have he := (fixedT_spec hs h).2
  rw [show h - fixedT s h - h = -fixedT s h by ring]
  rw [show h - fixedT s h = (s/(1-s))*L (fixedT s h) by linarith only [he]]
  rw [L, mul_assoc, div_mul_cancel₀ _ (E_pos _).ne', mul_one]

end Outlet.Extreme

