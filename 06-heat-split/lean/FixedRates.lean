import FloorShare

/-! Algebra for the moving hot-side parameter at fixed outlet.
Use divisions only after checking the signs of the denominators. -/
noncomputable section
namespace Outlet.Extreme
open Adjust Real Set

def fixedScale (h t : ℝ) : ℝ :=
  h + E h * (I t / E t) * ((h-t) / (I h-I t))

def fixedDecay (h t : ℝ) : ℝ := L h / fixedScale h t

theorem fixed_L_pos (x : ℝ) : 0 < L x := div_pos one_pos (E_pos _)

theorem fixed_scale_pos {h t : ℝ} (hh : 0 ≤ h) (ht : t < h) :
    0 < fixedScale h t :=
  add_pos_of_nonneg_of_pos hh (mul_pos (mul_pos (E_pos h)
    (div_pos (integralM_pos _ _) (E_pos t)))
      (div_pos (sub_pos.mpr ht) (sub_pos.mpr (I_strict ht))))

theorem fixed_scale_product {h t : ℝ} (ht : t < h) :
    fixedScale h t * (E t * (I h - I t)) = (E h-E t)*(1+h*I t) := by
  have hj := sub_pos.mpr (I_strict ht)
  have he := E_pos t
  rw [fixedScale]
  field_simp
  rw [E_I h, E_I t]
  ring

theorem fixed_parameter {s h t : ℝ} (hs : s ∈ Ioo 0 1) (_ht : t < h)
    (he : h = t + (s/(1-s))*L t) :
    (h-t) / s = h + 1/E t := by
  have hd := sub_pos.mpr hs.2
  have hp := hs.1
  rw [L_balance] at he
  rw [div_eq_iff hp.ne']
  have h₁ : (h-t)*(1-s) = s*(t+1/E t) := by
    rw [he,add_sub_cancel_left]
    field_simp
  linarith only [h₁]

theorem fixed_duty_identity {s h t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t < h)
    (he : h = t + (s/(1-s))*L t) :
    (1 - s*L h/(h-t))*((h-t)/s) = 1/E t - 1/E h := by
  have hp := hs.1
  have hb := sub_pos.mpr ht
  rw [sub_mul,one_mul, fixed_parameter hs ht he]
  have eq : s*L h/(h-t) * (h+1/E t) = L h := by
    rw [← fixed_parameter hs ht he]
    field_simp
  rw [eq,L_balance]
  ring

theorem fixed_duty_lt_one {s h t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t < h)
    (he : h = t + (s/(1-s))*L t) :
    s*L h/(h-t) < 1 := by
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (div_pos (sub_pos.mpr ht) hs.1).le
  rw [fixed_duty_identity hs ht he]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (E_pos t) (E_strict ht))

theorem fixed_aux_ratio {s h t : ℝ} (hs : s ∈ Ioo 0 1) (hh : 0 ≤ h) (ht : t < h)
    (he : h = t + (s/(1-s))*L t) (hg : gain t / L t = I t / E t) :
    (1 - 1/(1+(s/(1-s))*gain t))/(h-t) = I t / (1+h*I t) := by
  have hp := sub_pos.mpr ht
  have h₁ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hh (integralM_pos 0 t).le)
  have h₂ := E_pos t
  have ha : (s/(1-s))*gain t = (h-t)*I t / E t := by
    rw [he,add_sub_cancel_left,mul_div_assoc,← hg]
    have hl := fixed_L_pos t
    have hz := sub_pos.mpr hs.2
    field_simp
    ring
  have hb : 1 + (h-t)*I t / E t = (1+h*I t) / E t := by
    field_simp
    linarith only [E_I t]
  rw [ha,hb]
  change 0 < 1+h*I t at h₁
  field_simp
  rw [E_I t]
  ring

theorem fixed_drop_ratio {h t : ℝ} (hh : 0 ≤ h) :
    I h / E h - I t / (1+h*I t) =
    (I h - I t)/(E h*(1+h*I t)) := by
  have hp : 0 < 1+h*I t :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hh (integralM_pos _ _).le)
  have he := E_pos h
  field_simp
  rw [E_I h]
  ring

theorem fixed_ratio_decay {s h t : ℝ} (hs : s ∈ Ioo 0 1) (hh : 0 ≤ h) (ht : t < h)
    (he : h = t + (s/(1-s))*L t) :
    s*L h/(h-t) * ((I h-I t)/(E h*(1+h*I t))) =
    (1-s*L h/(h-t)) * fixedDecay h t := by
  have hp := hs.1
  have hb := sub_pos.mpr ht
  have hd : 0 < 1+h*I t :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hh (integralM_pos _ _).le)
  have hl := fixed_scale_pos hh ht
  have hh' := E_pos h
  have ht' := E_pos t
  apply mul_right_cancel₀ (show (h-t)/s ≠ 0 from (div_pos hb hp).ne')
  have h₁ : s*L h/(h-t) * ((I h-I t)/(E h*(1+h*I t))) * ((h-t)/s) =
      L h * ((I h-I t)/(E h*(1+h*I t))) := by field_simp; ring
  rw [h₁,mul_right_comm (1-_) _ ((h-t)/s), fixed_duty_identity hs ht he, fixedDecay]
  field_simp
  linear_combination (L h * E h) * (fixed_scale_product ht)

end Outlet.Extreme
