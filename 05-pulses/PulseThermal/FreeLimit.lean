import PulseThermal.FreeBand

/-! Every positive separation is suboptimal for the certified ripple.
The limiting estimator can nevertheless be approached by finite differences
using two distinct observations, both within a single period. -/

noncomputable section
open Set
namespace PulseThermal.Free

variable {A B C p E l t r s h z : ℝ}

theorem exp_remainder (hz : 0 ≤ z) :
    0 ≤ Real.exp (-z)-1+z ∧ Real.exp (-z)-1+z ≤ z^2 := by
  constructor
  · linarith only [Real.add_one_le_exp (-z)]
  · have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp z) (Real.exp_pos (-z)).le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at ha
    apply le_of_mul_le_mul_left _ (show 0 < z+1 by linarith)
    linarith only [ha,pow_nonneg hz 3]

theorem damped_square (hp : 0 < p) (hz : 0 ≤ z) :
    Real.exp (-p*z)*z^2 ≤ 4/p^2 := by
  have e := Real.add_one_le_exp (p*z/2)
  have h0 := div_nonneg (mul_nonneg hp.le hz) (by norm_num : (0:ℝ) ≤ 2)
  have e2 := mul_self_le_mul_self h0 (le_trans (by linarith) e)
  rw [← Real.exp_add,show p*z/2+p*z/2 = p*z by ring] at e2
  have ht := mul_le_mul_of_nonneg_right e2 (Real.exp_pos (-p*z)).le
  rw [← Real.exp_add,show p*z+ -p*z = 0 by ring,Real.exp_zero] at ht
  rw [le_div_iff₀ (sq_pos_of_pos hp)]
  linarith only [ht]

theorem quotient_cost (hp : 0 < p) (hC : 0 < C) (hh : 0 < h) (hz : 0 ≤ z) :
    |trial p (p+h) A (-(B+C/h)) (C/h) z - limitPlane A B C p z| ≤
      (4*C/p^2)*h := by
  obtain ⟨h0,h1⟩ := exp_remainder (mul_nonneg hh.le hz)
  have he : Real.exp (-(p+h)*z) = Real.exp (-p*z) * Real.exp (-(h*z)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hj : trial p (p+h) A (-(B+C/h)) (C/h) z - limitPlane A B C p z =
      (C/h*Real.exp (-p*z))*(Real.exp (-(h*z))-1+h*z) := by
    unfold trial limitPlane
    rw [he]
    field_simp
    ring
  have ha : 0 ≤ C/h*Real.exp (-p*z) := by positivity
  rw [hj,abs_of_nonneg (mul_nonneg ha h0)]
  calc
    _ ≤ C/h*Real.exp (-p*z)*(h*z)^2 := mul_le_mul_of_nonneg_left h1 ha
    _ = C*h*(Real.exp (-p*z)*z^2) := by field_simp; ring
    _ ≤ C*h*(4/p^2) := mul_le_mul_of_nonneg_left (damped_square hp hz) (by positivity)
    _ = _ := by ring

theorem plane_from_z {u v a b c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : |1-a| ≤ E) (he : ∀ z : ℝ, 0 ≤ z → |dataKernel z - trial u v a b c z| ≤ E) :
    ∀ x ∈ UnitSeg, |kernel (1/2) x - plane u v a b c x| ≤ E := by
  intro x hx
  rcases hx.1.eq_or_lt with h0|hp
  · subst x
    rw [kernel_zero Half.unit.1,plane,Real.zero_rpow hu.ne',Real.zero_rpow hv.ne']
    simpa only [mul_zero,add_zero] using ha
  · have h := he (-Real.log x) (neg_nonneg.mpr (Real.log_nonpos hp.le hx.2))
    simp only [dataKernel,trial,neg_neg,neg_mul_neg] at h
    rw [Half.eval hx,plane,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp]
    rw [mul_comm (Real.log x) u,mul_comm (Real.log x) v,
        show Real.log x * (1/2) = Real.log x / 2 by ring]
    exact h

theorem Ripple.implement (m : Ripple A B C p E l t r s) (hh : 0 < h) :
    ∀ x ∈ UnitSeg, |kernel (1/2) x - plane p (p+h) A (-(B+C/h)) (C/h) x| ≤
      E+(4*C/p^2)*h := by
  have hp := m.hp
  have hc := m.hC
  apply plane_from_z hp (add_pos hp hh)
  · exact m.tail.le.trans (le_add_of_nonneg_right (by positivity))
  intro z hz
  refine (abs_sub_le _ (limitPlane A B C p z) _).trans (add_le_add (m.uniform hz) ?_)
  rw [abs_sub_comm]
  exact quotient_cost hp hc hh hz

theorem Ripple.approach (m : Ripple A B C p E l t r s) (hu : p < 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ h ∈ Ioo 0 (1-p), achievable (1/2) p (p+h) (E+ε) := by
  have hp := m.hp
  have hc := m.hC
  let M := 4*C/p^2
  have hm : 0 < M := by unfold M; positivity
  let w := min ((1-p)/2) (ε/M)
  have hw : 0 < w := lt_min (half_pos (sub_pos.mpr hu)) (div_pos he hm)
  have hw1 : w < 1-p := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr hu))
  have hw2 : M*w ≤ ε := by
    rw [mul_comm,← le_div_iff₀ hm]
    exact min_le_right _ _
  refine ⟨w,⟨hw,hw1⟩,(affine Half.unit.1 hp (add_pos hp hw)).mpr ?_⟩
  exact ⟨A,-(B+C/w),C/w,fun x hx => (m.implement hw x hx).trans (add_le_add_left hw2 _)⟩

def allBounds (d : ℝ) : Set ℝ :=
  {b | ∃ u v : ℝ, 0 < u ∧ u < v ∧ achievable d u v b}

theorem Ripple.infimum (m : Ripple A B C p E l t r s) (hu : p < 1) :
    IsGLB (allBounds (1/2)) E ∧ E ∉ allBounds (1/2) := by
  have excl : E ∉ allBounds (1/2) := by
    rintro ⟨u,v,hu',hv,h⟩
    exact m.contacts.impossible hu' hv h
  refine ⟨⟨?_,?_⟩,excl⟩
  · rintro e ⟨u,v,hu',hv,f,h⟩
    by_contra! hne
    exact m.contacts.impossible hu' hv ⟨f,fun μ hm => (h μ hm).trans hne.le⟩
  · intro b hb
    by_contra! hne
    obtain ⟨w,hw,he⟩ := m.approach hu (half_pos (sub_pos.mpr hne))
    have h := hb (show E+(b-E)/2 ∈ allBounds (1/2) from
        ⟨p,p+w,m.hp,lt_add_of_pos_right _ hw.1,he⟩)
    linarith only [h,hne]

end PulseThermal.Free
