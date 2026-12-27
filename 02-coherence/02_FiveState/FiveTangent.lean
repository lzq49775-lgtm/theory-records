import FiveScalar
import Mathlib.Data.Real.Pi.Bounds

noncomputable section
namespace Five
open Real Set Finset
set_option maxHeartbeats 1200000

private def remainderTerm (z : ℝ) := sin z - z*cos z - (sin z)^3/3

private theorem trig_remainder {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ π) :
    (sin z)^3/3 ≤ sin z - z*cos z := by
  have hd (s : ℝ) : HasDerivAt remainderTerm (sin s * (s - sin s * cos s)) s := by
    unfold remainderTerm
    convert ((hasDerivAt_sin s).sub ((hasDerivAt_id' s).mul
      (hasDerivAt_cos s))).sub (((hasDerivAt_sin s).pow 3).div_const 3) using 1
    norm_num
    ring
  have hm : MonotoneOn remainderTerm (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    obtain ⟨ha,hb⟩ := interior_subset hs
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ha hb
    rw [(hd s).deriv]
    exact mul_nonneg hsin (sub_nonneg.mpr ((mul_le_of_le_one_right hsin (cos_le_one s)).trans
      (Real.sin_le ha)))
  have h := hm (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩) ⟨hz,hz'⟩ hz
  simp [remainderTerm] at h
  linarith

def cotW (t : ℝ) := cos (π*t) / sin (π*t)
def F (t : ℝ) := t * cotW t + t^2
def D (t : ℝ) := cotW t - π*t/(sin (π*t))^2 + 2*t

private theorem sin_ok {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1/2)) : 0 < sin (π*t) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
    (mul_lt_of_lt_one_right pi_pos (by linarith [ht.2]))

private theorem dcot {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1/2)) :
    HasDerivAt cotW (-π/(sin (π*t))^2) t := by
  have hp := (hasDerivAt_id' t).const_mul π
  have hsin := sin_ok ht
  unfold cotW
  convert hp.cos.div hp.sin hsin.ne' using 1
  dsimp
  field_simp
  have e := congrArg (fun a : ℝ => π*a * sin (π*t)^2) (sin_sq_add_cos_sq (π*t))
  dsimp at e
  linarith only [e]

private theorem dF {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1/2)) : HasDerivAt F (D t) t := by
  unfold F D
  convert ((hasDerivAt_id' t).mul (dcot ht)).add ((hasDerivAt_id' t).pow 2) using 1
  norm_num
  ring

private theorem dD {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1/2)) :
    HasDerivAt D (2 - 2*π*(sin (π*t) - π*t*cos (π*t))/(sin (π*t))^3) t := by
  have hp := (hasDerivAt_id' t).const_mul π
  have hsin := sin_ok ht
  unfold D
  convert ((dcot ht).sub (hp.div (hp.sin.pow 2) (pow_ne_zero 2 hsin.ne'))).add
    ((hasDerivAt_id' t).const_mul 2) using 1
  norm_num
  field_simp
  ring

private theorem D_anti : AntitoneOn D (Ioc (0 : ℝ) (1/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    (fun t ht => (dD ht).continuousAt.continuousWithinAt)
    (fun t ht => (dD (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have h := interior_subset ht
  have hp := sin_ok h
  rw [(dD h).deriv, sub_nonpos, le_div_iff₀ (by positivity)]
  have hmul := mul_lt_of_lt_one_right pi_pos (show t < 1 by linarith [h.2])
  have hr := trig_remainder (mul_pos pi_pos h.1).le hmul.le
  have hu := mul_le_mul_of_nonneg_left hr pi_pos.le
  have hpi := Real.pi_gt_d4
  norm_num at hpi
  have h3 : (3 : ℝ) ≤ π := by linarith
  linarith only [hu, mul_le_mul_of_nonneg_right h3 (show 0 ≤ (sin (π*t))^3 by positivity)]

def q0 := (1/5 : ℝ) * cotW (1/5)
def b0 := π*(1/5)/(sin (π*(1/5)))^2 - cotW (1/5)

private theorem support {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1/2)) :
    t * cotW t ≤ q0 - b0*(t-1/5) - (t-1/5)^2 := by
  have segment {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1/2)) (hb : b ∈ Ioc (0 : ℝ) (1/2))
      (hab : a < b) : D b * (b-a) ≤ F b - F a ∧ F b - F a ≤ D a * (b-a) := by
    have hsub : Icc a b ⊆ Ioc (0 : ℝ) (1/2) :=
      fun _ h => ⟨ha.1.trans_le h.1, h.2.trans hb.2⟩
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F D hab
      (fun _ h => (dF (hsub h)).continuousAt.continuousWithinAt)
      (fun _ h => dF (hsub (Ioo_subset_Icc_self h)))
    have hm := hsub (Ioo_subset_Icc_self hu)
    rw [← (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he]
    exact ⟨mul_le_mul_of_nonneg_right (D_anti hm hb hu.2.le) (sub_nonneg.mpr hab.le),
      mul_le_mul_of_nonneg_right (D_anti ha hm hu.1.le) (sub_nonneg.mpr hab.le)⟩
  have ha : (1/5 : ℝ) ∈ Ioc (0 : ℝ) (1/2) := by constructor <;> norm_num
  have h : F t - F (1/5) ≤ D (1/5) * (t-1/5) := by
    rcases lt_trichotomy t (1/5) with h|h|h
    · linarith only [(segment ht ha h).1]
    · simp [h]
    · exact (segment ha ht h).2
  unfold F D at h
  unfold q0 b0
  linarith only [h]


def k0 : ℝ := (3 + √5)/40

theorem constants : Coeff k0 q0 b0 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hr := Real.sqrt_nonneg 5
  have cl : 130901/1000000 ≤ k0 := by unfold k0; nlinarith
  have cu : k0 ≤ 130902/1000000 := by unfold k0; nlinarith
  have hcos : cos (π*(1/5)) = (1+√5)/4 := by rw [← div_eq_mul_one_div, cos_pi_div_five]
  have hh : (cos (π*(1/5)))^2 = 5*k0 := by rw [hcos]; unfold k0; nlinarith
  have hh' : (sin (π*(1/5)))^2 = 1-5*k0 := by linarith [sin_sq_add_cos_sq (π*(1/5))]
  have hp : 0 < sin (π*(1/5)) := sin_ok (by constructor <;> norm_num)
  have hq0 : 0 < q0 := by unfold q0 cotW; rw [hcos]; positivity
  have he : (1/5-k0)*q0^2 = k0/25 := by
    unfold q0 cotW
    rw [mul_pow, div_pow, div_pow, hh, hh']
    have hz : 0 < 1-5*k0 := by linarith
    field_simp
    ring
  have hl : 27527/100000 ≤ q0 := by
    apply le_of_not_gt
    intro h
    have hq : q0^2 ≤ (27527/100000 : ℝ)^2 := pow_le_pow_left₀ hq0.le h.le 2
    have hz := mul_le_mul (show 1/5-k0 ≤ 1/5-130901/1000000 by linarith) hq
      (sq_nonneg q0) (by norm_num)
    linarith
  have hu : q0 ≤ 27528/100000 := by
    apply le_of_not_gt
    intro h
    have hq : (27528/100000 : ℝ)^2 ≤ q0^2 := pow_le_pow_left₀ (by norm_num) h.le 2
    have hz := mul_le_mul (show 1/5-130902/1000000 ≤ 1/5-k0 by linarith) hq
      (sq_nonneg _) (by linarith)
    linarith
  refine ⟨⟨by linarith,by linarith⟩,⟨hl,hu⟩,?_,he⟩
  have hz : 0 < 1-5*k0 := by linarith
  have hl' : 442/1000 + 5*(27528/100000) ≤ π*(1/5)/(1-5*k0) := by
    rw [le_div_iff₀ hz]
    have hpi := Real.pi_gt_d4
    norm_num at hpi
    linarith
  have hu' : π*(1/5)/(1-5*k0) ≤ 443/1000 + 5*(27527/100000) := by
    rw [div_le_iff₀ hz]
    have hpi := Real.pi_lt_d4
    norm_num at hpi
    linarith
  unfold b0
  rw [hh']
  unfold q0 at hl hu
  constructor <;> linarith

/-- A bound for any finite normalized side sequence under the weighted cotangent estimate. -/
theorem length_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ) {x y : ℝ}
    (hw : ∀ i ∈ s, w i ∈ Icc (0 : ℝ) (1/2))
    (h1 : ∑ i ∈ s, w i = 1) (h2 : ∑ i ∈ s, (w i)^2 = x)
    (hy : 0 ≤ y) (hangle : y ≤ ∑ i ∈ s, (w i)^2 * cotW (w i)) :
    (x-k0)*y^2 ≤ k0*x^2 := by
  have hx : x ≤ 1/2 := by
    have h : ∑ i ∈ s, (w i)^2 ≤ ∑ i ∈ s, (1/2)*w i :=
      sum_le_sum fun i hi => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hw i hi).2 (hw i hi).1
    rw [h2, ← mul_sum, h1, mul_one] at h
    exact h
  apply scalar s w constants (fun i hi => (hw i hi).1) h1 h2 hx hy
  have h : ∑ i ∈ s, (w i)^2 * cotW (w i) ≤ ∑ i ∈ s,
      (q0*w i - b0*((w i)^2 - 1/5*w i) - w i*(w i - 1/5)^2) := by
    apply sum_le_sum
    intro i hi
    rcases (hw i hi).1.eq_or_lt with h|h
    · simp [← h]
    · linarith only [mul_le_mul_of_nonneg_left (support ⟨h,(hw i hi).2⟩) h.le]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum,
    h1, h2] at h
  linarith only [hangle, h]

#print axioms length_bound
end Five
