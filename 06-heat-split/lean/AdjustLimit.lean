import AdjustMoments
import AdjustControl

/-!
Implicit root for the bound on the positive, signed AMTD argument. All
arguments b of upperArg used for the root equation are nonnegative.
-/
noncomputable section
namespace Adjust
open Set

def upperArg (k d b : ℝ) := if k ≤ d then k else d*k/(k+(k-d)*b)

def demand (k d b : ℝ) := scale k * moment (upperArg k d b)

def Root (k d b : ℝ) := 0 < b ∧ b = demand k d b

variable {k K d b c : ℝ}

theorem upper_den (hk : 0 < k) (hl : d ≤ k) (hb : 0 ≤ b) :
    0 < k + (k-d)*b := add_pos_of_pos_of_nonneg hk (mul_nonneg (sub_nonneg.mpr hl) hb)

theorem upper_after (hk : 0 < k) (hl : d ≤ k) (b : ℝ) :
    upperArg k d b = d*k/(k+(k-d)*b) := by
  rcases hl.eq_or_lt with rfl | h
  · rw [upperArg, if_pos le_rfl, sub_self, zero_mul, add_zero, mul_div_cancel_right₀ _ hk.ne']
  · rw [upperArg, if_neg (not_le_of_gt h)]

theorem upper_le (hk : 0 < k) (hd : 0 < d) (hb : 0 ≤ b) : upperArg k d b ≤ d := by
  rcases le_total k d with h | h
  · rwa [upperArg, if_pos h]
  · rw [upper_after hk h, div_le_iff₀ (upper_den hk h hb)]
    linarith only [mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr h) hb)]

theorem upper_antitone (hk : 0 < k) (hd : 0 < d) (hb : 0 ≤ b) (hbc : b ≤ c) :
    upperArg k d c ≤ upperArg k d b := by
  rcases le_total k d with h | h
  · simp [upperArg, h]
  · rw [upper_after hk h, upper_after hk h]
    exact div_le_div_of_nonneg_left (mul_pos hd hk).le (upper_den hk h hb)
      (add_le_add_left (mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr h)) _)

theorem demand_antitone (hk : 0 < k) (hd : 0 < d) (hb : 0 ≤ b) (hbc : b ≤ c) :
    demand k d c ≤ demand k d b :=
  mul_le_mul_of_nonneg_left (moment_strict.monotone (upper_antitone hk hd hb hbc)) (scale_pos hk).le

theorem demand_pos (hk : 0 < k) (d b : ℝ) : 0 < demand k d b :=
  mul_pos (scale_pos hk) (moment_pos _)

theorem demand_continuous (hk : 0 < k) (d : ℝ) :
    ContinuousOn (demand k d) (Icc 0 (scale k)) := by
  have hc : ContinuousOn (upperArg k d) (Icc 0 (scale k)) := by
    unfold upperArg
    by_cases h : k ≤ d
    · simp only [if_pos h]
      exact continuousOn_const
    · simp only [if_neg h]
      exact continuousOn_const.div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun _ hx => (upper_den hk (le_of_not_ge h) hx.1).ne')
  exact continuousOn_const.mul (moment_continuous.comp_continuousOn hc)

theorem compare_root (hk : 0 < k) (hd : 0 < d) (h : Root k d b) (hc : 0 ≤ c) :
    b ≤ c ↔ demand k d c ≤ c := by
  constructor
  · intro hbc
    exact (demand_antitone hk hd h.1.le hbc).trans (h.2.ge.trans hbc)
  · intro h'
    by_contra! hcb
    exact (not_le_of_gt hcb) (h.2.le.trans ((demand_antitone hk hd hc hcb.le).trans h'))

theorem root_unique (hk : 0 < k) (hd : 0 < d) (h : Root k d b) (h' : Root k d c) :
    b = c := by
  exact le_antisymm ((compare_root hk hd h h'.1.le).mpr h'.2.ge)
    ((compare_root hk hd h' h.1.le).mpr h.2.ge)

theorem root_exists_unique (hk : 0 < k) (hd : 0 < d) (hd' : d ≤ 2) :
    ∃! b, Root k d b := by
  let f := fun x => x - demand k d x
  have hp := scale_pos hk
  have h₁ : f 0 ≤ 0 := by
    dsimp only [f]
    linarith only [demand_pos hk d 0]
  have h₂ : 0 ≤ f (scale k) := by
    have hm := moment_half _ ((upper_le hk hd hp.le).trans hd')
    exact sub_nonneg.mpr (by unfold demand; linarith only [hp, mul_le_mul_of_nonneg_left hm hp.le])
  have hf : ContinuousOn f (Icc 0 (scale k)) := continuousOn_id.sub (demand_continuous hk d)
  obtain ⟨v, _, he⟩ := intermediate_value_Icc hp.le hf (show (0:ℝ) ∈ Icc _ _ from ⟨h₁, h₂⟩)
  have hv : v = demand k d v := sub_eq_zero.mp he
  have hr : Root k d v := ⟨hv.symm ▸ demand_pos hk d v, hv⟩
  exact ⟨v, hr, fun _ h => root_unique hk hd h hr⟩

/-- A total real function. Only the physical parameter range enters the theorems. -/
def sharpBeta (k d : ℝ) :=
  if h : 0 < k ∧ 0 < d ∧ d ≤ 2 then
    (root_exists_unique h.1 h.2.1 h.2.2).exists.choose
  else 0

def sharpAlpha (k d : ℝ) := 1 / (1 + sharpBeta k d)

theorem sharpBeta_spec (hk : 0 < k) (hd : 0 < d) (hd' : d ≤ 2) :
    Root k d (sharpBeta k d) := by
  rw [sharpBeta, dif_pos (show 0 < k ∧ 0 < d ∧ d ≤ 2 from ⟨hk, hd, hd'⟩)]
  exact (root_exists_unique hk hd hd').exists.choose_spec

theorem sharpAlpha_bounds (hk : 0 < k) (hd : 0 < d) (hd' : d ≤ 2) :
    0 < sharpAlpha k d ∧ sharpAlpha k d < 1 := by
  have hp := (sharpBeta_spec hk hd hd').1
  unfold sharpAlpha
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith only [hp])⟩

end Adjust
end

/-!
Monotonicity of the positive root in k using finite differences. In the
decreasing part of the argument bound, compare the two demands at the
smaller equipment's root. No implicit differentiation is needed.
-/
noncomputable section
namespace Adjust

variable {k K d b c : ℝ}

theorem scale_lt (hk : 0 < k) : scale k < k := by
  rw [scale, div_lt_iff₀ (by positivity)]
  linarith only [hk]

theorem scale_ratio_strict (hk : 0 < k) (h : k < K) : scale k * K < scale K * k := by
  have hK := hk.trans h
  rw [scale, scale, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos hk hK) (sub_pos.mpr h)]

theorem scale_strict (hk : 0 < k) (h : k < K) : scale k < scale K := by
  apply lt_of_mul_lt_mul_right _ hk.le
  exact lt_trans (mul_lt_mul_of_pos_left h (scale_pos hk)) (scale_ratio_strict hk h)

theorem upper_difference (hd : 0 < d) (hl : d ≤ k) (h : k < K) (hb : 0 < b) :
    (upperArg k d b - upperArg K d b) * ((k+(k-d)*b) * (K+(K-d)*b)) =
      d^2 * b * (K-k) := by
  have hk := hd.trans_le hl
  have hK := hk.trans h
  have h₁ := upper_den hk hl hb.le
  have h₂ := upper_den hK (hl.trans h.le) hb.le
  rw [upper_after hk hl, upper_after hK (hl.trans h.le)]
  field_simp
  ring

theorem moment_drop (hd : 0 < d) (hd' : d ≤ 2) (hl : d ≤ k) (h : k < K) (hb : 0 < b) :
    (moment (upperArg k d b) - moment (upperArg K d b)) * (k*K) ≤ b * (K-k) := by
  have hk := hd.trans_le hl
  have hK := hk.trans h
  have h₁ := upper_den hk hl hb.le
  have h₂ := upper_den hK (hl.trans h.le) hb.le
  have he := upper_difference hd hl h hb
  have hp : 0 ≤ upperArg k d b - upperArg K d b := by
    apply nonneg_of_mul_nonneg_left _ (mul_pos h₁ h₂)
    rw [he]
    exact (mul_pos (mul_pos (sq_pos_of_pos hd) hb) (sub_pos.mpr h)).le
  have hh : k*K ≤ (k+(k-d)*b) * (K+(K-d)*b) := by
    exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl) hb.le))
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hl.trans h.le)) hb.le)) hK.le h₁.le
  have h₃ : d^2 ≤ 4 := by linarith only [mul_self_le_mul_self hd.le hd']
  have h₄ := mul_le_mul_of_nonneg_right (moment_slope (sub_nonneg.mp hp)) (mul_pos hk hK).le
  have h₅ := mul_le_mul_of_nonneg_right h₃ (mul_pos hb (sub_pos.mpr h)).le
  linarith only [h₄, mul_le_mul_of_nonneg_left hh hp, he, h₅]

theorem roots_after (hd : 0 < d) (hd' : d ≤ 2) (hl : d ≤ k) (h : k < K)
    (hb : Root k d b) (hc : Root K d c) : b < c := by
  have hk := hd.trans_le hl
  have hK := hk.trans h
  have h₁ := moment_drop hd hd' hl h hb.1
  have h₂ : b < k * moment (upperArg k d b) :=
    hb.2.trans_lt (mul_lt_mul_of_pos_right (scale_lt hk) (moment_pos _))
  have h₃ : k * moment (upperArg k d b) < K * moment (upperArg K d b) := by
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith only [h₁, mul_lt_mul_of_pos_right h₂ (sub_pos.mpr h)]
  apply lt_of_not_ge
  intro hcb
  have h₄ := ((compare_root hK hd hc hb.1.le).mp hcb).trans hb.2.le
  unfold demand at h₄
  linarith only [mul_le_mul_of_nonneg_right h₄ hK.le,
    mul_lt_mul_of_pos_right (scale_ratio_strict hk h) (moment_pos (upperArg k d b)),
    mul_lt_mul_of_pos_left h₃ (scale_pos hK)]

theorem roots_before (hk : 0 < k) (h : k < K) (hr : K ≤ d)
    (hb : Root k d b) (hc : Root K d c) : b < c := by
  have h₁ := hb.2
  have h₂ := hc.2
  rw [demand, upperArg, if_pos (h.le.trans hr)] at h₁
  rw [demand, upperArg, if_pos hr] at h₂
  rw [h₁, h₂]
  exact mul_lt_mul_of_pos_right (scale_strict hk h) (moment_pos k) |>.trans
    (mul_lt_mul_of_pos_left (moment_strict h) (scale_pos (hk.trans h)))

theorem sharpBeta_strict (hd : 0 < d) (hd' : d ≤ 2) (hk : 0 < k) (h : k < K) :
    sharpBeta k d < sharpBeta K d := by
  have hb := sharpBeta_spec hk hd hd'
  have hc := sharpBeta_spec (hk.trans h) hd hd'
  by_cases h₁ : d ≤ k
  · exact roots_after hd hd' h₁ h hb hc
  by_cases h₂ : K ≤ d
  · exact roots_before hk h h₂ hb hc
  have hm := sharpBeta_spec hd hd hd'
  exact (roots_before hk (lt_of_not_ge h₁) le_rfl hb hm).trans
    (roots_after hd hd' le_rfl (lt_of_not_ge h₂) hm hc)

theorem sharpAlpha_strict (hd : 0 < d) (hd' : d ≤ 2) (hk : 0 < k) (h : k < K) :
    sharpAlpha K d < sharpAlpha k d := by
  have h₁ := (sharpBeta_spec hk hd hd').1
  have h₂ := (sharpBeta_spec (hk.trans h) hd hd').1
  rw [sharpAlpha, sharpAlpha, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [sharpBeta_strict hd hd' hk h]

end Adjust
end

/-!
Exact uniform sufficient fraction, including the zero move. The signed
argument is bounded from above only. This includes the two-sided test and
the entire strict physical domain when d = 2.
-/
noncomputable section
namespace Adjust

variable {k K a d s : ℝ}

theorem small_closed (hk : 0 < k) (hl : k ≤ d) (hd' : d ≤ 2) :
    sharpAlpha k d = (k+2) * (1 - (1+k) * Real.exp (-k)) / k^2 := by
  have h := sharpBeta_spec hk (hk.trans_le hl) hd'
  have hp := h.1
  have he := h.2
  rw [demand, upperArg, if_pos hl, scale, moment, if_neg hk.ne'] at he
  have h₁ := E_gap hk.ne'
  have h₂ : 0 < k + 2 := by positivity
  have h₃ := Real.exp_pos k
  rw [sharpAlpha, div_eq_iff (by positivity), Real.exp_neg, he]
  rw [show Real.exp k = k * E k + 1 by linarith only [E_equation k]]
  have h₄ : 0 < k * E k + 1 := by linarith only [E_equation k, h₃]
  field_simp
  ring

theorem beta_test (hk : 0 < k) (hd : 0 < d) (hd' : d ≤ 2) (ha : 0 < a) :
    a ≤ sharpAlpha k d ↔ sharpBeta k d ≤ beta a := by
  have hp := (sharpBeta_spec hk hd hd').1
  rw [sharpAlpha, beta, le_div_iff₀ (by positivity), le_div_iff₀ ha]
  constructor <;> intro h <;> linarith only [h]

theorem bound_eq_cap (hk : 0 < k) (hd : 0 < d) (hl : d ≤ k) (ha : 0 < a) (hb : a < 1) :
    upperArg k d (beta a) = cap k d a := by
  have h₁ := upper_den hk hl (beta_pos ha hb).le
  have h₂ := cap_den hd ha hl
  rw [upper_after hk hl, cap, div_eq_div_iff h₁.ne' h₂.ne', beta]
  field_simp
  ring

variable {σ ι : Type*} {H p r : σ → ℝ} {t : σ}

theorem exact_arg_bound (ht : 0 < r t) (hd : 0 < d) (ha : 0 < a) (hb : a < 1)
    (hs : 0 < s) (hsd : arg r t s ≤ d) :
    arg r t (blend a s) ≤ upperArg (r t) d (beta a) := by
  rcases le_total (r t) d with h | h
  · rw [upperArg, if_pos h]
    exact (arg_lt_k ht (blend_pos ha hb hs)).le
  · rw [bound_eq_cap ht hd h ha hb]
    exact arg_cap hd ha hb h hs hsd

theorem uniform_threshold (ht : 0 < r t) (hK : r t ≤ K) (hd : 0 < d) (hd' : d ≤ 2)
    (ha : 0 < a) (hc : a ≤ sharpAlpha K d) (hs : 0 < s) (hsd : arg r t s ≤ d) :
    scale (r t) * moment (arg r t (blend a s)) ≤ beta a := by
  have hp := ht.trans_le hK
  have hb := hc.trans_lt (sharpAlpha_bounds hp hd hd').2
  have hm : sharpBeta (r t) d ≤ sharpBeta K d := by
    rcases hK.eq_or_lt with h | h
    · rw [h]
    · exact (sharpBeta_strict hd hd' ht h).le
  have he := (compare_root ht hd (sharpBeta_spec ht hd hd') (beta_pos ha hb).le).mp
    (hm.trans ((beta_test hp hd hd' ha).mp hc))
  exact le_trans (mul_le_mul_of_nonneg_left
    (moment_strict.monotone (exact_arg_bound ht hd ha hb hs hsd)) (scale_pos ht).le) he

variable [Fintype ι] [Nonempty ι] {b : ι → List σ} {x y : ι → ℝ}

/-- The bound applies also when the maximum admissible k is not attained. -/
theorem sharp_guarantee (h : Design H r p b x y) (hK : 0 < K)
    (hk : ∀ i, ∀ t ∈ b i, r t ≤ K) (hd : 0 < d) (hd' : d ≤ 2)
    (hy : ∀ i, ∀ t ∈ b i, arg r t (y i) ≤ d)
    (ha : 0 ≤ a) (hc : a ≤ sharpAlpha K d) : Guarantee H r p b x y a := by
  have hpos : ∀ u, 0 < u → u ≤ sharpAlpha K d → Guarantee H r p b x y u := by
    intro u hu hle
    apply checked_guarantee h hu (hle.trans_lt (sharpAlpha_bounds hK hd hd').2)
    exact fun i t ht _ => uniform_threshold (h.capacity i t ht) (hk i t ht) hd hd'
      hu hle (h.final.pos i) (hy i t ht)
  rcases ha.eq_or_lt with rfl | ha'
  · have hv := hpos _ (sharpAlpha_bounds hK hd hd').1 le_rfl
    have hm : move 0 y = (fun _ => 1) := by ext; simp [move, blend]
    refine ⟨hv.path, (hv.path 0 le_rfl zero_le_one).2, hv.nominal, ?_, ?_⟩
    · simp [hm]
    · intro hmax
      exact ⟨(hv.optimum hmax).1, by simp [hm]⟩
  · exact hpos _ ha' hc

theorem full_domain_guarantee (h : Design H r p b x y) (hK : 0 < K)
    (hk : ∀ i, ∀ t ∈ b i, r t ≤ K) (ha : 0 ≤ a) (hc : a ≤ sharpAlpha K 2) :
    Guarantee H r p b x y a := by
  apply sharp_guarantee h hK hk (by norm_num) le_rfl _ ha hc
  intro i t ht
  exact ((am_hot_iff (h.capacity i t ht) (h.final.pos i)).mp (h.final.hot i t ht)).le

end Adjust
end

/-!
Optimality at the single-stage level. A fraction above the root already
fails the chord at an actual strictly feasible receiving rate. Turning that
failure into a constrained network example needs a donor construction.
-/
noncomputable section
namespace Adjust
open Set

variable {K d a b u : ℝ}

theorem safe_le_sharp (h : Safe K d a) : a ≤ sharpAlpha K d := by
  have hK := h.dpos.trans_le h.order
  have hp := (beta_pos h.lower h.upper).le
  rw [beta_test hK h.dpos h.dmax h.lower,
    compare_root hK h.dpos (sharpBeta_spec hK h.dpos h.dmax) hp,
    demand, bound_eq_cap hK h.dpos h.order h.lower h.upper]
  have hu : cap K d a < 6 := by
    linarith only [cap_le h.dpos h.lower h.upper h.order, h.dmax]
  apply le_trans (mul_le_mul_of_nonneg_left (moment_pade _ hu) (scale_pos hK).le)
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hu), mul_comm (scale _)]
  exact h.large

theorem upper_inside (hK : 0 < K) (hd : 0 < d) (hb : 0 ≤ b) :
    0 < upperArg K d b ∧ upperArg K d b ≤ K := by
  rcases le_total K d with h | h
  · rw [upperArg, if_pos h]
    exact ⟨hK, le_rfl⟩
  · refine ⟨?_, (upper_le hK hd hb).trans h⟩
    rw [upper_after hK h]
    exact div_pos (mul_pos hd hK) (upper_den hK h hb)

theorem bad_interior (hK : 0 < K) (hd : 0 < d) (hd' : d ≤ 2)
    (ha : sharpAlpha K d < a) (hb : a ≤ 1) :
    ∃ u, 0 < u ∧ u < upperArg K d (beta a) ∧ beta a < scale K * moment u := by
  have ha' := (sharpAlpha_bounds hK hd hd').1.trans ha
  have hp : 0 ≤ beta a := div_nonneg (sub_nonneg.mpr hb) ha'.le
  let U := upperArg K d (beta a)
  have hu : 0 < U := (upper_inside hK hd hp).1
  let f := fun z => scale K * moment z
  have hs : StrictMono f := fun _ _ h => mul_lt_mul_of_pos_left (moment_strict h) (scale_pos hK)
  have hf : Continuous f := continuous_const.mul moment_continuous
  have ht : beta a < f U := by
    apply lt_of_not_ge
    intro h
    apply (not_le_of_gt ha)
    rw [beta_test hK hd hd' ha', compare_root hK hd (sharpBeta_spec hK hd hd') hp]
    exact h
  obtain ⟨m, hm, h'⟩ := exists_between (max_lt (hs hu) ht)
  obtain ⟨u, _, he⟩ := intermediate_value_Icc hu.le hf.continuousOn
    (show m ∈ Icc (f 0) (f U) from ⟨(le_max_left _ _).trans hm.le, h'.le⟩)
  rw [← he] at hm h'
  exact ⟨u, hs.lt_iff_lt.mp ((le_max_left _ _).trans_lt hm), hs.lt_iff_lt.mp h',
    (le_max_right _ _).trans_lt hm⟩

variable {σ : Type*} {r : σ → ℝ} {t : σ} {s : ℝ}

theorem interior_rate (ht : 0 < r t) (hd : 0 < d) (ha : 0 < a) (hb : a ≤ 1)
    (hu : 0 < u) (hv : u < upperArg (r t) d (beta a)) :
    ∃ s, 1 < s ∧ arg r t s < d ∧ arg r t (blend a s) = u := by
  have hp : 0 ≤ beta a := div_nonneg (sub_nonneg.mpr hb) ha.le
  have hk := hv.trans_le (upper_inside ht hd hp).2
  have hden := sub_pos.mpr hk
  let z := r t / (r t - u)
  have hz : 1 < z := (one_lt_div hden).mpr (by linarith only [hu])
  let s := 1 + (z-1)/a
  have hs : 1 < s := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hz) ha)
  have he : blend a s = z := by
    dsimp [blend, s]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ ha.ne', add_sub_cancel]
  have he' : arg r t (blend a s) = u := by
    rw [he, arg, div_eq_iff (one_pos.trans hz).ne']
    dsimp [z]
    field_simp
    ring
  refine ⟨s, hs, ?_, he'⟩
  rcases le_total (r t) d with h | h
  · exact (arg_lt_k ht (one_pos.trans hs)).trans_le h
  · have hcap : upperArg (r t) d (beta a) = cap (r t) d a := by
      rcases hb.eq_or_lt with h₁ | h₁
      · rw [upper_after ht h, h₁]
        simp [cap, beta, mul_comm]
      · exact bound_eq_cap ht hd h ha h₁
    rw [← he', hcap, arg, cap,
      div_lt_div_iff₀ (he.symm ▸ (one_pos.trans hz) : 0 < blend a s) (cap_den hd ha h),
      blend] at hv
    rw [arg, div_lt_iff₀ (one_pos.trans hs)]
    apply lt_of_mul_lt_mul_left _ (mul_pos ht ha).le
    linarith only [hv]

theorem lm_lt_am (hk : 0 < r t) (hs : 0 < s) (hu : arg r t s ≠ 0) :
    lm r t s < am r t s := by
  have := E_pos (arg r t s)
  have hd : 0 < 1 + r t * E (arg r t s) := by positivity
  have hd' : 0 < r t + (r t + 2) * s := by positivity
  have hm := moment_pos (arg r t s)
  rw [moment, if_neg hu] at hm
  rw [lt_div_iff₀ (E_gap hu), zero_mul] at hm
  have he := hm
  dsimp [lm, am]
  generalize E (arg r t s) = e at *
  unfold arg at he
  have hp := mul_pos hs he
  have he' : 0 < (r t * (s-1) - s*2) * e + 2*s := by
    convert hp using 1
    field_simp
  rw [div_div, div_lt_div_iff₀ (mul_pos hd hs) hd']
  linarith only [mul_pos hk he']

theorem stage_failure (ht : 0 < r t) (hd : 0 < d) (hd' : d ≤ 2)
    (ha : sharpAlpha (r t) d < a) (hb : a ≤ 1) :
    ∃ s, 1 < s ∧ am r t s < 1 ∧ F (am r) t s < 1 ∧ |arg r t s| < d ∧
      F (lm r) t (blend a s) < (1-a) * F (am r) t 1 + a * F (am r) t s := by
  have ha' := (sharpAlpha_bounds ht hd hd').1.trans ha
  obtain ⟨u, hu, hv, hm⟩ := bad_interior ht hd hd' ha hb
  obtain ⟨s, hs, hsd, he⟩ := interior_rate ht hd ha' hb hu hv
  have hs' := one_pos.trans hs
  have hg : 0 < arg r t s := div_pos (mul_pos ht (sub_pos.mpr hs)) hs'
  refine ⟨s, hs, ?_, (am_hot_iff ht hs').mpr (hsd.trans_le hd'),
    by rwa [abs_of_pos hg], ?_⟩
  · rw [am, div_lt_iff₀ (by positivity)]
    linarith only [mul_lt_mul_of_pos_left hs (by positivity : 0 < r t + 2)]
  · rcases hb.eq_or_lt with h | h
    · rw [h]
      simp only [blend, one_mul, sub_self, zero_mul, zero_add, add_sub_cancel]
      exact mul_lt_mul_of_pos_left (lm_lt_am ht hs' hg.ne') hs'
    · apply lt_of_not_ge
      intro hch
      have hf := (threshold_iff ht ha' h hs' hs.ne').mp hch
      rw [he] at hf
      exact (not_le_of_gt hm) hf

theorem stage_iff (ht : 0 < r t) (hd : 0 < d) (hd' : d ≤ 2)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    (∀ s, 0 < s → am r t s < 1 → F (am r) t s < 1 → |arg r t s| ≤ d →
      Chord (am r) (lm r) a s t) ↔ a ≤ sharpAlpha (r t) d := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hc
    obtain ⟨s, hs, hr, hf, he, hbad⟩ := stage_failure ht hd hd' hc hb
    exact (not_le_of_gt hbad) (h s (one_pos.trans hs) hr hf he.le)
  · intro hc s hs _ _ he
    rcases ha.eq_or_lt with h | h
    · simp [← h, Chord, blend, F, lm_nominal ht]
    · apply chord_of_threshold ht h (hc.trans_lt (sharpAlpha_bounds ht hd hd').2) hs
      exact fun _ => uniform_threshold ht le_rfl hd hd' h hc hs (le_trans (le_abs_self _) he)

end Adjust
end
