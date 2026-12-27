import PulseThermal.FreeLimit

/-! Symmetric exponent differences. Bounds on both remainders hold
on the whole half-line including the fast and slow limiting scales. -/
noncomputable section
open Set
namespace PulseThermal.Free

def evenDiff (x : ℝ) := Real.exp x + Real.exp (-x) - 2
def oddDiff (x : ℝ) := Real.exp x - Real.exp (-x) - 2*x

theorem even_est {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evenDiff x ∧ evenDiff x ≤ x^2*Real.exp x := by
  have h1 : 0 ≤ 1-Real.exp (-x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have h2 : 1-Real.exp (-x) ≤ x := by linarith only [Real.add_one_le_exp (-x)]
  have he : evenDiff x = (1-Real.exp (-x))^2*Real.exp x := by
    have ha : Real.exp (-x)*Real.exp x = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    unfold evenDiff
    linear_combination (2-Real.exp (-x))*ha
  rw [he]
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 2) (Real.exp_pos _).le⟩

theorem odd_slope (x : ℝ) : HasDerivAt oddDiff (evenDiff x) x := by
  have h := hasDerivAt_id' x
  convert (h.exp.sub (h.neg.exp)).sub (h.const_mul 2) using 1
  unfold evenDiff
  ring

theorem odd_est {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ oddDiff x ∧ oddDiff x ≤ x^3*Real.exp x/3 := by
  rcases hx.eq_or_lt with hz|hp
  · subst x
    norm_num [oddDiff]
  have hc : Continuous oddDiff := continuous_iff_continuousAt.mpr fun t => (odd_slope t).continuousAt
  have h0 : oddDiff 0 = 0 := by norm_num [oddDiff]
  constructor
  · obtain ⟨t,ht,e⟩ := mvt (g := evenDiff) hp hc.continuousOn (fun t _ => odd_slope t)
    rw [h0,sub_zero,sub_zero] at e
    exact (mul_nonneg (even_est ht.1.le).1 hp.le).trans_eq e.symm
  let f := fun t : ℝ => oddDiff t-t^3*Real.exp x/3
  let g := fun t : ℝ => evenDiff t-t^2*Real.exp x
  have hg (t : ℝ) : HasDerivAt f (g t) t := by
    convert (odd_slope t).sub ((((hasDerivAt_id' t).pow 3).mul_const (Real.exp x)).div_const 3) using 1
    unfold g
    norm_num
    ring
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  obtain ⟨t,ht,he⟩ := mvt (g := g) hp hcf.continuousOn (fun t _ => hg t)
  have hd : g t ≤ 0 := sub_nonpos.mpr ((even_est ht.1.le).2.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2.le) (sq_nonneg _)))
  have h := he.trans_le (mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hp.le))
  unfold f at h
  rw [h0] at h
  linarith only [h]

theorem exp_lower : 2.6 ≤ Real.exp 1 := by
  have h := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1/16)) 16
  rw [← Real.exp_nat_mul,show ((16:ℕ):ℝ)*(1/16) = 1 by norm_num] at h
  exact le_trans (by norm_num) h

theorem lower_tangent {y : ℝ} (hy : 0 ≤ y) : 2.6*y ≤ Real.exp y := by
  have he : y ≤ Real.exp (y-1) := by simpa using Real.add_one_le_exp (y-1)
  have h := mul_le_mul exp_lower he hy (Real.exp_pos 1).le
  rwa [← Real.exp_add,add_sub_cancel] at h

theorem damped {a z : ℝ} (ha : 0.52 ≤ a) (hz : 0 ≤ z) :
    z^2*Real.exp (-a*z) ≤ 2.2 ∧ z^3*Real.exp (-a*z) ≤ 11 := by
  have h0 : 0 ≤ a*z := mul_nonneg (le_trans (by norm_num) ha) hz
  have h := mul_le_mul_of_nonneg_right ha hz
  have ht (n : ℕ) (hn : 0 < (n:ℝ)) :
      (2.6*(0.52*z/n))^n * Real.exp (-a*z) ≤ 1 := by
    have hp : 2.6*(0.52*z/n) ≤ Real.exp (a*z/n) :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hn.le)
        (by norm_num : (0:ℝ) ≤ 2.6)).trans (lower_tangent (div_nonneg h0 hn.le))
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp n)
      (Real.exp_pos (-a*z)).le
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hn.ne',← Real.exp_add,
      neg_mul,add_neg_cancel,Real.exp_zero] at he
    rwa [neg_mul]
  have h2 := ht 2 (by norm_num)
  have h3 := ht 3 (by norm_num)
  push_cast at h2 h3
  constructor
  · linarith only [h2]
  · linarith only [h3]

end PulseThermal.Free
