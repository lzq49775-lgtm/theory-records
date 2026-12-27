import Analysis

/-! The two-parameter scalar form of (5). For the j-gon use
u = tan(π/j), C = 2j/sin(2π/j), so 2√(u/C) is its unit-mass edge length. -/
noncomputable section
namespace RingTransfer.Scalar
open Real Set
set_option maxHeartbeats 1200000
variable {C u t s b : ℝ}

def fee (C u t : ℝ) := C/2 * log ((t+u)/(t-u))
def slope (C u t : ℝ) := C*u/(t^2-u^2)
def tilted (C u b t : ℝ) := fee C u t + b*t
def arm {ι : Type*} (C u : ℝ) (standard : ι → Prop) : Arm ι where
  threshold := u
  F := fee C u
  β := slope C u
  H := kernel C (2*√(u/C))
  len := 2*√(u/C)
  standard := standard

lemma fee_pos (hC : 0 < C) (hu : 0 < u) (ht : u < t) : 0 < fee C u t :=
  mul_pos (div_pos hC (by norm_num)) (log_pos ((one_lt_div (sub_pos.mpr ht)).mpr (by linarith)))

lemma diff_pos (hu : 0 < u) (ht : u < t) : 0 < t^2-u^2 := by
  rw [sq_sub_sq]
  exact mul_pos (add_pos (hu.trans ht) hu) (sub_pos.mpr ht)

lemma slope_pos (hC : 0 < C) (hu : 0 < u) (ht : u < t) : 0 < slope C u t :=
  div_pos (mul_pos hC hu) (diff_pos hu ht)

lemma slope_anti (hC : 0 < C) (hu : 0 < u) : StrictAntiOn (slope C u) (Ioi u) := by
  intro y hy z _ hyz
  exact div_lt_div_of_pos_left (mul_pos hC hu) (diff_pos hu hy)
    (sub_lt_sub_right ((sq_lt_sq₀ (hu.trans hy).le (hu.trans (lt_trans hy hyz)).le).mpr hyz) _)

lemma slope_onto (hC : 0 < C) (hu : 0 < u) (hb : 0 < b) :
    ∃ s, u < s ∧ b = slope C u s := by
  have h := div_pos (mul_pos hC hu) hb
  have h' := add_pos_of_nonneg_of_pos (sq_nonneg u) h
  refine ⟨√(u^2+C*u/b),?_,?_⟩
  · apply (sq_lt_sq₀ hu.le (sqrt_nonneg _)).mp
    rw [sq_sqrt h'.le]
    exact lt_add_of_pos_right _ h
  · unfold slope
    rw [sq_sqrt h'.le,add_sub_cancel_left]
    field_simp

lemma tilted_deriv (C b : ℝ) (hu : 0 < u) (ht : u < t) :
    HasDerivAt (tilted C u b) (b - slope C u t) t := by
  have h1 := sub_pos.mpr ht
  have h2 := add_pos (hu.trans ht) hu
  have h3 := div_pos h2 h1
  unfold tilted fee slope
  convert (((((hasDerivAt_id' t).add_const u).div
    ((hasDerivAt_id' t).sub_const u) h1.ne').log h3.ne').const_mul
      (C/2)).add ((hasDerivAt_id' t).const_mul b) using 1
  rw [sq_sub_sq]
  field_simp
  ring

lemma tilted_min (hC : 0 < C) (hu : 0 < u) (hs : u < s) (ht : u < t) (hne : s ≠ t) :
    tilted C u (slope C u s) s < tilted C u (slope C u s) t := by
  let f := tilted C u (slope C u s)
  have hd (v : ℝ) (hv : u < v) : HasDerivAt f (slope C u s - slope C u v) v :=
    tilted_deriv _ _ hu hv
  rcases lt_or_gt_of_ne hne with h | h
  · have hm : StrictMonoOn f (Icc s t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc s t)
        (fun v hv => (hd v (hs.trans_le hv.1)).continuousAt.continuousWithinAt)
      intro v hv
      rw [interior_Icc] at hv
      have hv' := hs.trans hv.1
      rw [(hd v hv').deriv]
      exact sub_pos.mpr (slope_anti hC hu hs hv' hv.1)
    exact hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
  have hm : StrictAntiOn f (Icc t s) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc t s)
      (fun v hv => (hd v (ht.trans_le hv.1)).continuousAt.continuousWithinAt)
    intro v hv
    rw [interior_Icc] at hv
    have hv' := ht.trans hv.1
    rw [(hd v hv').deriv]
    exact sub_neg.mpr (slope_anti hC hu hv' hs hv.2)
  exact hm ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h

lemma kernel_and_elasticity (hC : 0 < C) (hu : 0 < u) (ht : u < t) :
    kernel C (2*√(u/C)) (slope C u t) = tilted C u (slope C u t) t ∧
    elasticity (u / √(t^2-u^2)) = 2*(slope C u t*t)/(fee C u t + slope C u t*t) := by
  let d := √(t^2-u^2)
  have hd : 0 < d := sqrt_pos.mpr (diff_pos hu ht)
  have hd2 : d^2 = t^2-u^2 := sq_sqrt (diff_pos hu ht).le
  have hp := slope_pos hC hu ht
  have hp' := div_pos hu hC
  have hx : √(slope C u t)/2 * (2*√(u/C)) = u/d := by
    apply (sq_eq_sq₀ (by positivity) (div_pos hu hd).le).mp
    rw [mul_pow,div_pow,mul_pow,sq_sqrt hp.le,sq_sqrt hp'.le,div_pow,hd2]
    unfold slope
    have h := diff_pos hu ht
    field_simp
    ring
  have hr : root (u/d) = t/d := by
    apply (sq_eq_sq₀ (root_pos _).le (div_pos (hu.trans ht) hd).le).mp
    rw [root_sq,div_pow,div_pow]
    field_simp
    linarith only [hd2]
  have hs : (u/d + t/d)^2 = (t+u)/(t-u) := by
    rw [← add_div,div_pow,hd2,sq_sub_sq]
    have h1 := sub_pos.mpr ht
    have h2 := add_pos (hu.trans ht) hu
    field_simp
    ring
  have ha : asinh (u/d) = log ((t+u)/(t-u))/2 := by
    unfold asinh
    rw [hr,← hs,log_pow]
    norm_num
  have hmul : C*(u/d*(t/d)) = slope C u t*t := by
    unfold slope
    rw [← hd2]
    field_simp
    ring
  have he : C*psi (u/d) = fee C u t + slope C u t*t := by
    unfold psi fee
    rw [hr,ha]
    linarith only [hmul]
  constructor
  · unfold kernel
    rw [hx]
    exact he
  · change elasticity (u/d) = _
    rw [← he,← hmul]
    unfold elasticity
    rw [hr]
    have h0 := (psi_pos (div_pos hu hd)).ne'
    field_simp
    ring

lemma kernel_touch (hC : 0 < C) (hu : 0 < u) (ht : u < t) :
    kernel C (2*√(u/C)) (slope C u t) = tilted C u (slope C u t) t :=
  (kernel_and_elasticity hC hu ht).1

theorem crossing_order {B v : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hv : 0 < v) (hvu : v < u) (ht : u < t) (he : fee C u t = fee B v t) :
    slope B v t < slope C u t := by
  have hu := hv.trans hvu
  have ht' := hvu.trans ht
  have hp := hu.trans ht
  have h1 := sqrt_pos.mpr (diff_pos hu ht)
  have h2 := sqrt_pos.mpr (diff_pos hv ht')
  have h3 : √(t^2-u^2) < √(t^2-v^2) := by
    apply sqrt_lt_sqrt (diff_pos hu ht).le
    linarith only [(sq_lt_sq₀ hv.le hu.le).mpr hvu]
  have h4 := (div_lt_div_of_pos_left hv h1 h3).trans (div_lt_div_of_pos_right hvu h1)
  have hm := elasticity_mono (div_pos hv h2) (div_pos hu h1) h4
  rw [(kernel_and_elasticity hB hv ht').2,(kernel_and_elasticity hC hu ht).2,← he] at hm
  have hf := fee_pos hC hu ht
  have h₁ := add_pos hf (mul_pos (slope_pos hB hv ht') hp)
  have h₂ := add_pos hf (mul_pos (slope_pos hC hu ht) hp)
  have hlt := (div_lt_div_iff₀ h₁ h₂).mp hm
  apply lt_of_mul_lt_mul_right _ (mul_pos hp hf).le
  linarith only [hlt]

theorem tangency {ι : Type*} (standard : ι → Prop) (hC : 0 < C) (hu : 0 < u) :
    Tangent (arm C u standard) := by
  have main (t : ℝ) (ht : u < t) (b : ℝ) (hb : 0 < b) :
      kernel C (2*√(u/C)) b ≤ tilted C u b t ∧
        (kernel C (2*√(u/C)) b = tilted C u b t ↔ b = slope C u t) := by
    obtain ⟨s,hs,rfl⟩ := slope_onto hC hu hb
    rw [kernel_touch hC hu hs]
    by_cases h : s = t
    · subst t
      exact ⟨le_rfl,iff_of_true rfl rfl⟩
    have hlt := tilted_min hC hu hs ht h
    exact ⟨hlt.le,iff_of_false hlt.ne (fun e => h ((slope_anti hC hu).injOn hs ht e))⟩
  exact ⟨fun _ ht => slope_pos hC hu ht,
    fun _ hb => kernel_pos hC (mul_pos (by norm_num) (sqrt_pos.mpr (div_pos hu hC))) hb,
    fun t ht b hb => (main t ht b hb).1,fun t ht b hb => (main t ht b hb).2⟩

#print axioms crossing_order
#print axioms fee_pos
#print axioms tilted_min
#print axioms kernel_touch
#print axioms tangency
end RingTransfer.Scalar
