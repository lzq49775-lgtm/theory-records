import AdjustTransfer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Matched nominal capacities. k t is the stage conductance divided by
the nominal branch capacity. The AMTD rational law extends to all w > 0. -/
noncomputable section
namespace Adjust

variable {σ : Type*} (k : σ → ℝ)

def am (t : σ) (w : ℝ) := 2 * k t / (k t + (k t + 2) * w)
def amD (t : σ) (w : ℝ) := am k t w ^ 2 / 2

variable {k} {t : σ} {s w : ℝ}

theorem am_pos (hk : 0 < k t) (hs : 0 < s) : 0 < am k t s := by
  unfold am
  positivity

theorem am_falling (hk : 0 < k t) : Falling (am k) t := by
  intro u v hu huv
  unfold am
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ k t + 2)) _)

theorem am_derivative (hk : 0 < k t) (hs : 0 < s) :
    RateDerivative (am k) (amD k) t s := by
  have hn : 0 < k t + (k t + 2) * s := by positivity
  have h := (hasDerivAt_const s (2 * k t)).div
    (((hasDerivAt_id' s).const_mul (k t + 2)).const_add (k t)) hn.ne'
  refine ⟨_, h, ?_⟩
  dsimp [amD, am]
  field_simp
  ring

theorem am_tangent_gap (hk : 0 < k t) (hs : 0 < s) (hw : 0 < w) :
    F (am k) t s + (w-s) * amD k t s - F (am k) t w =
    2 * k t ^ 2 * (k t + 2) * (w-s)^2 /
      ((k t + (k t + 2) * s)^2 * (k t + (k t + 2) * w)) := by
  have h₁ : 0 < k t + (k t + 2) * s := by positivity
  have h₂ : 0 < k t + (k t + 2) * w := by positivity
  unfold amD F am
  field_simp
  ring

theorem am_support {L : σ → ℝ → ℝ} (hk : 0 < k t) (hs : 0 < s) (hw : 0 < w)
    (hr : am k t s ≤ 1) (hl : L t w ≤ am k t w) :
    Support (am k) L (amD k) s w t := by
  refine ⟨⟨?_, ?_⟩, hl, ?_⟩
  · unfold amD
    positivity
  · unfold amD
    have h := (am_pos hk hs).le
    linarith only [h, mul_le_mul_of_nonneg_left hr h]
  · apply sub_nonneg.mp
    rw [am_tangent_gap hk hs hw]
    positivity

end Adjust
end

/-! Two scalar estimates used in the exact counterflow comparison. -/
noncomputable section
namespace Adjust
open Real

def E (u : ℝ) := if u = 0 then 1 else (exp u - 1) / u

/-- Closed form of the ratio of exponential moments. -/
def moment (u : ℝ) :=
  if u = 0 then 1/3 else ((u - 2) * E u + 2) / (u * (E u - 1))

theorem E_pos (u : ℝ) : 0 < E u := by
  rcases lt_trichotomy u 0 with h | h | h
  · rw [E, if_neg h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr h)) h
  · simp [h, E]
  · rw [E, if_neg h.ne']
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) h

theorem E_equation (u : ℝ) : u * E u = exp u - 1 := by
  by_cases h : u = 0
  · simp [h]
  · rw [E, if_neg h, mul_div_cancel₀ _ h]

theorem E_gap {u : ℝ} (hu : u ≠ 0) : 0 < u * (E u - 1) := by
  rw [mul_sub, E_equation, mul_one]
  linarith only [add_one_lt_exp hu]

theorem exp_compare (u : ℝ) : 0 ≤ (u - 2) * E u + 2 := by
  let f := fun x : ℝ => (x - 2) * exp x + x + 2
  have hm : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun x => (x - 1) * exp x + 1)
    · intro x
      have hi := hasDerivAt_id' x
      convert ((((hi.sub_const 2).mul (hasDerivAt_exp x)).add hi).add_const 2) using 1
      ring
    · intro x
      change 0 ≤ (x - 1) * exp x + 1
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos x).ne'] at h
      linarith only [h]
  have he : u * ((u - 2) * E u + 2) = f u := by
    dsimp [f]
    linarith only [congrArg ((u - 2) * ·) (E_equation u)]
  have h₀ : f 0 = 0 := by simp [f]
  rcases lt_trichotomy u 0 with h | h | h
  · apply nonneg_of_mul_nonpos_right _ h
    rw [he, ← h₀]
    exact hm h.le
  · simp [h, E]
  · apply nonneg_of_mul_nonneg_right _ h
    rw [he, ← h₀]
    exact hm h.le

/-- The [2/2] Padé quotient times exp(-x) decreases on the real line. -/
theorem exp_pade (u : ℝ) :
    (6-u) * ((u - 2) * E u + 2) ≤ 2 * (u * (E u - 1)) := by
  let f := fun x : ℝ => (x^2 + 6*x + 12) * exp (-x) / (x^2 - 6*x + 12)
  let d := fun x : ℝ => -(x^4) * exp (-x) / (x^2 - 6*x + 12)^2
  have hden : ∀ x : ℝ, 0 < x^2 - 6*x + 12 := by
    intro x
    linarith only [sq_nonneg (x-3)]
  have hd : ∀ x, HasDerivAt f (d x) x := by
    intro x
    have hi := hasDerivAt_id' x
    have h₁ := ((hi.pow 2).add (hi.const_mul 6)).add_const 12
    have h₂ := ((hi.pow 2).sub (hi.const_mul 6)).add_const 12
    convert ((h₁.mul hi.neg.exp).div h₂ (hden x).ne') using 1
    dsimp [d]
    ring
  have hm : Antitone f := by
    apply antitone_of_hasDerivAt_nonpos hd
    intro x
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le)
      (sq_nonneg _)
  have h₀ : f 0 = 1 := by norm_num [f]
  have hf : f u * (u^2 - 6*u + 12) * exp u = u^2 + 6*u + 12 := by
    dsimp [f]
    rw [div_mul_cancel₀ _ (hden u).ne', mul_assoc, exp_neg, inv_mul_cancel₀ (exp_pos u).ne', mul_one]
  have he : u * (2 * (u * (E u - 1)) - (6-u) * ((u-2)*E u + 2)) =
      (1 - f u) * (u^2 - 6*u + 12) * exp u := by
    linarith only [hf, congrArg ((u^2 - 6*u + 12) * ·) (E_equation u)]
  apply sub_nonneg.mp
  rcases lt_trichotomy u 0 with h | h | h
  · have h' := hm h.le
    rw [h₀] at h'
    apply nonneg_of_mul_nonpos_right _ h
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (hden u).le) (exp_pos _).le
  · simp [h, E]
  · have h' := hm h.le
    rw [h₀] at h'
    apply nonneg_of_mul_nonneg_right _ h
    rw [he]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h') (hden u).le) (exp_pos _).le

theorem moment_pade (u : ℝ) (hu : u < 6) : moment u ≤ 2/(6-u) := by
  by_cases h : u = 0
  · norm_num [moment, h]
  rw [moment, if_neg h, div_le_div_iff₀ (E_gap h) (sub_pos.mpr hu)]
  rw [mul_comm _ (6-u)]
  exact exp_pade u

theorem moment_half (u : ℝ) (hu : u ≤ 2) : moment u ≤ 1/2 := by
  apply le_trans (moment_pade u (by linarith))
  rw [div_le_iff₀ (by linarith : 0 < 6-u)]
  linarith

end Adjust
end

/-! Exact normalized counterflow law and its comparison with the rational
AMTD continuation. E removes the apparent singularity at w = 1. -/
noncomputable section
namespace Adjust

variable {σ : Type*} (k : σ → ℝ)
def arg (t : σ) (w : ℝ) := k t * (w - 1) / w
def lm (t : σ) (w : ℝ) :=
  let e := E (arg k t w)
  k t * e / (1 + k t * e) / w

variable {k} {t : σ} {s w : ℝ}

theorem lm_F (hw : 0 < w) :
    F (lm k) t w = k t * E (arg k t w) / (1 + k t * E (arg k t w)) := by
  exact mul_div_cancel₀ _ hw.ne'

theorem lm_nominal (hk : 0 < k t) : lm k t 1 = am k t 1 := by
  simp [lm, am, arg, E]
  have h₁ : 0 < 1 + k t := by positivity
  have h₂ : 0 < k t + (k t + 2) := by positivity
  field_simp
  ring

theorem lm_pos (hk : 0 < k t) (hw : 0 < w) : 0 < lm k t w := by
  have := E_pos (arg k t w)
  dsimp [lm]
  positivity

theorem lm_hot_gap (hk : 0 < k t) (hw : 0 < w) : F (lm k) t w < 1 := by
  have := E_pos (arg k t w)
  rw [lm_F hw, div_lt_iff₀ (by positivity : 0 < 1 + k t * E (arg k t w))]
  linarith

theorem lm_cold_gap_eq (hk : 0 < k t) (hw : 0 < w) :
    1 - lm k t w = Real.exp (arg k t w) / (1 + k t * E (arg k t w)) := by
  have h := E_pos (arg k t w)
  have hd : 0 < 1 + k t * E (arg k t w) := by positivity
  rw [← sub_add_cancel (Real.exp (arg k t w)) 1, ← E_equation]
  dsimp [lm]
  generalize E (arg k t w) = e at *
  unfold arg
  field_simp
  ring

theorem lm_cold_gap (hk : 0 < k t) (hw : 0 < w) : lm k t w < 1 := by
  have := E_pos (arg k t w)
  apply sub_pos.mp
  rw [lm_cold_gap_eq hk hw]
  positivity

/-- Exact relation between the two normalized terminal temperature gaps. -/
theorem lm_ratio (hk : 0 < k t) (hw : 0 < w) :
    1 - lm k t w = Real.exp (arg k t w) * (1 - F (lm k) t w) := by
  have := E_pos (arg k t w)
  have hd : 0 < 1 + k t * E (arg k t w) := by positivity
  rw [lm_cold_gap_eq hk hw, lm_F hw]
  field_simp

theorem lm_le_am (hk : 0 < k t) (hw : 0 < w) : lm k t w ≤ am k t w := by
  have := E_pos (arg k t w)
  have hd : 0 < 1 + k t * E (arg k t w) := by positivity
  have hd' : 0 < k t + (k t + 2) * w := by positivity
  have he := exp_compare (arg k t w)
  dsimp [lm, am]
  generalize E (arg k t w) = e at *
  unfold arg at he
  have hp := mul_nonneg hw.le he
  have he' : 0 ≤ (k t * (w-1) - w*2) * e + 2*w := by
    convert hp using 1
    field_simp
  rw [div_div, div_le_div_iff₀ (mul_pos hd hw) hd']
  linarith only [mul_nonneg hk.le he']

end Adjust
end

/-!
Exact per-stage threshold for the damped chord. The alternative rational
rule uses moment ≤ 1/2. It does not need evaluation of any exponential.
-/
noncomputable section
namespace Adjust

def scale (k : ℝ) := k * (k + 1) / (k + 2)
def beta (a : ℝ) := (1 - a) / a

variable {σ : Type*} {k : σ → ℝ} {t : σ} {a s w : ℝ}

theorem scale_pos {K : ℝ} (h : 0 < K) : 0 < scale K := by
  unfold scale
  positivity

theorem scale_mono {k K : ℝ} (hk : 0 < k) (h : k ≤ K) : scale k ≤ scale K := by
  have hK := hk.trans_le h
  unfold scale
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' := mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ k*K + 2*k + 2*K + 2)
  linarith only [h']

theorem am_nominal (hk : 0 < k t) : F (am k) t 1 = k t / (k t + 1) := by
  have h₁ : 0 < k t + 1 := by positivity
  have h₂ : 0 < k t + (k t + 2) := by positivity
  simp only [F, am, one_mul, mul_one]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem secant_residual (hk : 0 < k t) (ha : 0 < a) (hb : a < 1) (hs : 0 < s) :
    let z := blend a s
    let u := arg k t z
    let e := E u
    (F (lm k) t z - ((1-a)*F (am k) t 1 + a*F (am k) t s)) *
      ((1 + k t * e) * (k t + 1) * (k t + (k t + 2) * s)) =
      z * ((k t + 2) * beta a * (u * (e-1)) - k t * (k t + 1) * ((u-2)*e + 2)) := by
  have hz := blend_pos ha hb hs
  have he := E_pos (arg k t (blend a s))
  have hd : 0 < 1 + k t * E (arg k t (blend a s)) := by positivity
  have h₁ : 0 < k t + 1 := by positivity
  have h₂ : 0 < k t + (k t + 2)*s := by positivity
  dsimp only
  rw [lm_F hz, am_nominal hk]
  generalize E (arg k t (blend a s)) = e at *
  unfold arg beta F am
  field_simp
  unfold blend
  ring

theorem arg_ne (hk : 0 < k t) (ha : 0 < a) (hb : a < 1) (hs : 0 < s) (hne : s ≠ 1) :
    arg k t (blend a s) ≠ 0 := by
  apply div_ne_zero _ (blend_pos ha hb hs).ne'
  apply mul_ne_zero hk.ne'
  rw [blend, add_sub_cancel_left]
  exact mul_ne_zero ha.ne' (sub_ne_zero.mpr hne)

theorem threshold_iff (hk : 0 < k t) (ha : 0 < a) (hb : a < 1)
    (hs : 0 < s) (hne : s ≠ 1) :
    Chord (am k) (lm k) a s t ↔
    scale (k t) * moment (arg k t (blend a s)) ≤ beta a := by
  have hz := blend_pos ha hb hs
  have hu := arg_ne hk ha hb hs hne
  have he := E_pos (arg k t (blend a s))
  have hd : 0 < (1 + k t * E (arg k t (blend a s))) * (k t + 1) *
      (k t + (k t + 2)*s) := by positivity
  unfold Chord
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hd, secant_residual hk ha hb hs,
    mul_nonneg_iff_of_pos_left hz, sub_nonneg, moment, if_neg hu, scale,
    div_mul_div_comm, div_le_iff₀ (mul_pos (by positivity) (E_gap hu))]
  constructor <;> intro h <;> linarith only [h]

theorem chord_of_threshold (hk : 0 < k t) (ha : 0 < a) (hb : a < 1) (hs : 0 < s)
    (hc : s ≠ 1 → scale (k t) * moment (arg k t (blend a s)) ≤ beta a) :
    Chord (am k) (lm k) a s t := by
  by_cases h : s = 1
  · subst s
    simp only [Chord, blend, sub_self, mul_zero, add_zero, F, lm_nominal hk]
    exact le_of_eq (by ring)
  · exact (threshold_iff hk ha hb hs h).mpr (hc h)

end Adjust
end

/-!
A rational sufficient test for every stage with 0 < k ≤ K and the one-sided
proposal bound arg(s) ≤ d. Set d = min (user bound) K, or min 2 K by default.
The convexity test only needs endpoints d and K.
-/
noncomputable section
namespace Adjust

def cap (k d a : ℝ) := k * d * a / (k - (1-a)*d)

structure Safe (K d a : ℝ) : Prop where
  dpos : 0 < d
  dmax : d ≤ 2
  order : d ≤ K
  lower : 0 < a
  upper : a < 1
  small : 2 * scale d ≤ beta a * (6-d)
  large : 2 * scale K ≤ beta a * (6-cap K d a)

variable {K d a v s : ℝ}

theorem beta_pos (ha : 0 < a) (hb : a < 1) : 0 < beta a :=
  div_pos (sub_pos.mpr hb) ha

theorem cap_den (hd : 0 < d) (ha : 0 < a) (hv : d ≤ v) : 0 < v - (1-a)*d := by
  linarith only [hv, mul_pos ha hd]

theorem cap_start (hd : 0 < d) (ha : 0 < a) : cap d d a = d := by
  rw [cap, div_eq_iff (cap_den hd ha le_rfl).ne']
  ring

theorem cap_le (hd : 0 < d) (ha : 0 < a) (hb : a < 1) (hv : d ≤ v) :
    cap v d a ≤ d := by
  rw [cap, div_le_iff₀ (cap_den hd ha hv)]
  linarith only [mul_nonneg (mul_pos hd (sub_pos.mpr hb)).le (sub_nonneg.mpr hv)]

theorem scale_convex (hd : 0 < d) (hl : d ≤ v) (hr : v ≤ K) :
    (K-d) * scale v ≤ (K-v) * scale d + (v-d) * scale K := by
  have hv := hd.trans_le hl
  have hK := hv.trans_le hr
  have h₁ : 0 < d+2 := by positivity
  have h₂ : 0 < v+2 := by positivity
  have h₃ : 0 < K+2 := by positivity
  have he : (K-v) * scale d + (v-d) * scale K - (K-d) * scale v =
      2 * (v-d) * (K-v) * (K-d) / ((v+2)*(d+2)*(K+2)) := by
    unfold scale
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  have := sub_nonneg.mpr hl
  have := sub_nonneg.mpr hr
  have := sub_nonneg.mpr (hl.trans hr)
  positivity

set_option maxHeartbeats 800000 in
theorem cap_convex (hd : 0 < d) (ha : 0 < a) (hb : a < 1) (hl : d ≤ v) (hr : v ≤ K) :
    (K-d) * cap v d a ≤ (K-v) * cap d d a + (v-d) * cap K d a := by
  let c := (1-a)*d
  have hc : 0 < c := mul_pos (sub_pos.mpr hb) hd
  have h₁ : 0 < d-c := cap_den hd ha le_rfl
  have h₂ : 0 < v-c := cap_den hd ha hl
  have h₃ : 0 < K-c := cap_den hd ha (hl.trans hr)
  have he : (K-v) * cap d d a + (v-d) * cap K d a - (K-d) * cap v d a =
      d * a * c * (v-d) * (K-v) * (K-d) / ((v-c)*(d-c)*(K-c)) := by
    unfold cap
    change (K-v) * (d*d*a/(d-c)) + (v-d) * (K*d*a/(K-c)) - (K-d) * (v*d*a/(v-c)) = _
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  have := sub_nonneg.mpr hl
  have := sub_nonneg.mpr hr
  have := sub_nonneg.mpr (hl.trans hr)
  positivity

theorem safe_between (h : Safe K d a) (hl : d ≤ v) (hr : v ≤ K) :
    2 * scale v ≤ beta a * (6-cap v d a) := by
  rcases h.order.eq_or_lt with he | h'
  · rw [le_antisymm hr (he ▸ hl)]
    exact h.large
  have hc := cap_convex h.dpos h.lower h.upper hl hr
  rw [cap_start h.dpos h.lower] at hc
  have hb := (beta_pos h.lower h.upper).le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h')
  linarith only [scale_convex h.dpos hl hr, mul_le_mul_of_nonneg_left hc hb,
    mul_le_mul_of_nonneg_left h.small (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left h.large (sub_nonneg.mpr hl)]

variable {σ : Type*} {k : σ → ℝ} {t : σ}

theorem arg_lt_k (hk : 0 < k t) (hs : 0 < s) : arg k t s < k t := by
  rw [arg, div_lt_iff₀ hs]
  linarith only [hk]

theorem arg_cap (hd : 0 < d) (ha : 0 < a) (hb : a < 1)
    (hv : d ≤ k t) (hs : 0 < s) (hsd : arg k t s ≤ d) :
    arg k t (blend a s) ≤ cap (k t) d a := by
  rw [arg, div_le_iff₀ hs] at hsd
  rw [arg, cap, div_le_div_iff₀ (blend_pos ha hb hs) (cap_den hd ha hv), blend]
  linarith only [mul_le_mul_of_nonneg_left hsd (mul_pos ha (hd.trans_le hv)).le]

theorem safe_threshold (h : Safe K d a) (hk : 0 < k t) (hb : k t ≤ K)
    (hs : 0 < s) (hsd : arg k t s ≤ d) :
    scale (k t) * moment (arg k t (blend a s)) ≤ beta a := by
  let u := arg k t (blend a s)
  have hp := (beta_pos h.lower h.upper).le
  have ht : u ≤ 2 ∧ 2 * scale (k t) ≤ beta a * (6-u) := by
    rcases le_total (k t) d with hl | hl
    · have h₁ : u ≤ d := (arg_lt_k hk (blend_pos h.lower h.upper hs)).le.trans hl
      exact ⟨h₁.trans h.dmax, by linarith only [h.small, scale_mono hk hl,
        mul_le_mul_of_nonneg_left h₁ hp]⟩
    · have h₁ := arg_cap h.dpos h.lower h.upper hl hs hsd
      exact ⟨h₁.trans ((cap_le h.dpos h.lower h.upper hl).trans h.dmax),
        by linarith only [safe_between h hl hb, mul_le_mul_of_nonneg_left h₁ hp]⟩
  have hu : u < 6 := by linarith only [ht.1]
  apply le_trans (mul_le_mul_of_nonneg_left (moment_pade u hu) (scale_pos hk).le)
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hu), mul_comm (scale _)]
  exact ht.2

theorem safe_7 : Safe 7 2 (296972/1000000) := by
  constructor <;> norm_num [beta, cap, scale]

theorem safe_7_band : Safe 7 (27/100) (322019/1000000) := by
  constructor <;> norm_num [beta, cap, scale]

end Adjust
end
