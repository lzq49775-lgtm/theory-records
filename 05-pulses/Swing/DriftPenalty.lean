import Swing.DriftClosed

/-! An odd-length record suffers a strictly positive price of uncalibrated
linear trend. This applies also when each endpoint has bounded error. -/
noncomputable section
open Set Polynomial
open scoped Real
namespace PulseThermal.Swing.Cycle.Drift

variable {n : ℕ} {a d l : ℝ}

theorem coeff_one_pos (k : ℕ) : 0 < (P (k+1)).coeff 1 := by
  induction k with
  | zero => norm_num [P,coeff_add,coeff_C_mul,coeff_one,coeff_X]
  | succ k ih => exact ih.trans_le (p_pos (k+1) 1).2

theorem increasing {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (hn : 0 < n) : H n s < H n t := by
  rw [Cycle.expansion n s,Cycle.expansion n t]
  apply add_lt_add_right
  apply Finset.sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst.le _) (Cycle.weight_nonneg i)
  · refine ⟨⟨0,hn⟩,Finset.mem_univ _,?_⟩
    have h : 0 < (P n).coeff 1 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [hk]
      exact coeff_one_pos k
    simpa [Cycle.weight] using mul_lt_mul_of_pos_left hst h

theorem less (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) :
    (curve n a).eval 1 < gain n := by
  have hπ : a ≤ π := by linarith only [ha.2,gap_le hn,Real.pi_pos]
  have h := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨ha.1.le,hπ⟩ ha.1
  rw [Real.cos_zero] at h
  have hu : argument n a < 3 := by
    unfold argument left right
    linarith only [h,Real.cos_le_one (gap n-a)]
  rw [curve_arg,gain]
  exact increasing (by linarith only [argument_gt hn ha]) (by linarith only [hu]) (by omega)

theorem penalty (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) (hd : 0 ≤ d) (hl : 0 < l) :
    Thermo.radius n d l < radius (curve n a) d l := by
  have hc := gain_gt (by omega : 0 < n)
  have hp := curve_large hn (a:=a) ⟨ha.1.le,ha.2.le⟩
  have hb := (abs_le.mp (curve_bound hn (a:=a) ⟨ha.1.le,ha.2.le⟩ 0 ⟨by norm_num,le_rfl⟩)).2
  have h1 : 0 < gain n*l+2*d*(gain n-1) :=
    add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans hc) hl)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hc.le))
  have h2 : 0 < (curve n a).eval 1*l+margin (curve n a) d :=
    add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans hp) hl)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (hb.trans hp.le)))
  rw [Thermo.radius,radius,div_lt_div_iff₀ h1 h2,margin]
  linarith only [mul_pos (pow_pos hl 2) (sub_pos.mpr (less hn ha)),
    mul_nonneg (mul_nonneg (mul_nonneg hd hl.le) (sub_nonneg.mpr hb)) (sub_nonneg.mpr hc.le)]

theorem three : oddGain 3 = 25*Real.sqrt 7 := by
  have h : best 3 = Real.sqrt 7 := by
    unfold best gap
    norm_num [Real.cos_pi_div_three]
  have he := H_eq 3 ((Real.sqrt 7-1)/2)
  rw [show 1+2*((Real.sqrt 7-1)/2) = Real.sqrt 7 by ring] at he
  rw [oddGain,h,← he]
  norm_num [H_step,H_one,H_zero]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  linarith only [hs,congrArg (fun x => Real.sqrt 7*x) hs]

end PulseThermal.Swing.Cycle.Drift
