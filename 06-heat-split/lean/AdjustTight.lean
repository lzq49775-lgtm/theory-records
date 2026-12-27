import AdjustLimit

/-!
Two one-stage branches, with unit prices and common dimensionless
conductance K. The receiver has nominal capacity 1 and hot inlet 1.
The donor transfers the same actual quantity with a smaller relative
rate change. This construction imposes no equal nominal score constraint.
-/
noncomputable section
namespace Adjust
open Finset

def pair (s t : ℝ) : Bool → ℝ := fun i => if i then s else t
def single (i : Bool) : List Bool := [i]
def uniform (K : ℝ) : Bool → ℝ := fun _ => K

def ratioA (K s : ℝ) := am (uniform K) true s
def unitA (K s : ℝ) := F (am (uniform K)) true s
def unitL (K s : ℝ) := F (lm (uniform K)) true s

def pairGain (R : Bool → ℝ → ℝ) (H x y : Bool → ℝ) :=
  power H R (uniform 1) single x y - power H R (uniform 1) single x (uniform 1)

/-- Both endpoint proposals are strict, even for an externally imposed band. -/
def PairOK (K d : ℝ) (H x y : Bool → ℝ) :=
  Design H (uniform K) (uniform 1) single x y ∧
    ∀ i, |arg (uniform K) i (y i)| < d

variable {K d s t X h a : ℝ}

theorem pair_gain (R : Bool → ℝ → ℝ) (s t X h : ℝ) :
    pairGain R (pair 1 h) (pair 1 X) (pair s t) =
      F R true s - F R true 1 - X*h*(F R false 1 - F R false t) := by
  simp [pairGain, power, Fintype.sum_bool, value, temp, pair, uniform, single]
  ring

theorem pair_physics (hk : 0 < K) (hd : d ≤ 2) (hh : 0 < h) (hx : 0 < X)
    (hs : 1 < s) (ht : 0 < t) (hf : X*(1-t) = s-1)
    (hsd : |arg (uniform K) true s| < d) (htd : |arg (uniform K) false t| < d) :
    PairOK K d (pair 1 h) (pair 1 X) (pair s t) := by
  have hy : ∀ i, 0 < pair s t i := by
    intro i
    cases i
    exact ht
    exact one_pos.trans hs
  have hH : ∀ i, 0 < pair 1 h i := by intro i; cases i; exact hh; exact one_pos
  have hb : ∀ i, |arg (uniform K) i (pair s t i)| < d := by
    intro i
    cases i
    exact htd
    exact hsd
  refine ⟨⟨?_, fun _ _ _ => hk, fun _ => descending_unit _, ?_, ⟨⟨?_, hy, ?_⟩, ?_⟩⟩, hb⟩
  · intro i
    cases i
    exact hx
    exact one_pos
  · intro i
    refine ⟨trivial, hH i, am_pos hk one_pos, ?_⟩
    change 2*K / (K+(K+2)*1) < 1
    rw [div_lt_iff₀ (by positivity)]
    linarith
  · simp [Fintype.sum_bool, pair]
    linarith only [hf]
  · intro i
    have hp := hy i
    refine ⟨trivial, hH i, am_pos hk hp, ?_⟩
    have hl := (abs_lt.mp ((hb i).trans_le hd)).1
    rw [arg, lt_div_iff₀ hp] at hl
    change -2 * pair s t i < K * (pair s t i - 1) at hl
    change 2*K / (K+(K+2)*pair s t i) < 1
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hl]
  · intro i j hj
    have hj' : j = i := List.mem_singleton.mp hj
    subst j
    exact (am_hot_iff hk (hy i)).mpr ((abs_lt.mp ((hb i).trans_le hd)).2)

theorem ratioA_pos (hk : 0 < K) (hs : 0 < s) : 0 < ratioA K s :=
  am_pos (k := uniform K) (t := true) hk hs

theorem ratioA_strict (hk : 0 < K) (ht : 0 < t) (h : t < s) : ratioA K s < ratioA K t := by
  change 2*K/(K+(K+2)*s) < 2*K/(K+(K+2)*t)
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_left (mul_lt_mul_of_pos_left h (by positivity : 0 < K+2)) _)

theorem unitA_secant (hk : 0 < K) (hs : 0 < s) :
    unitA K s - unitA K 1 = (s-1) * ratioA K 1 * ratioA K s / 2 := by
  have h₁ : 0 < K+(K+2)*s := by positivity
  have h₂ : 0 < K+(K+2)*1 := by positivity
  simp only [unitA, ratioA, F, am, uniform]
  field_simp
  ring

theorem unitL_one (hk : 0 < K) : unitL K 1 = unitA K 1 := by
  unfold unitL unitA F
  rw [lm_nominal (k := uniform K) (t := true) hk]

theorem unitL_upper (hk : 0 < K) (ht : 0 < t) :
    unitA K 1 - unitL K t ≥ (1-t) * ratioA K 1^2/2 := by
  have h₁ : unitL K t ≤ unitA K t :=
    mul_le_mul_of_nonneg_left (lm_le_am (k := uniform K) (t := true) hk ht) ht.le
  have h₂ : 0 ≤ unitA K 1 + (t-1)* (ratioA K 1^2/2) - unitA K t := by
    change 0 ≤ F (am (uniform K)) true 1 + (t-1)*amD (uniform K) true 1 -
      F (am (uniform K)) true t
    rw [am_tangent_gap (k := uniform K) (t := true) hk one_pos ht]
    unfold uniform
    positivity
  linarith only [h₁, h₂]

theorem receiver_target (hk : 0 < K) (hs : 1 < s) :
    0 < (s-1) * ratioA K s^2 / 2 ∧
    (s-1) * ratioA K s^2 / 2 < unitA K s - unitA K 1 := by
  have hp := ratioA_pos hk (one_pos.trans hs)
  have h₁ := sub_pos.mpr hs
  have h₂ := ratioA_strict hk one_pos hs
  rw [unitA_secant hk (one_pos.trans hs)]
  exact ⟨by positivity, by linarith only [mul_lt_mul_of_pos_left h₂ (mul_pos h₁ hp)]⟩

theorem pair_optimal (hk : 0 < K) (hs : 1 < s)
    (hd : PairOK K d (pair 1 h) (pair 1 X) (pair s t))
    (he : (s-1) * h * ratioA K t^2 / 2 = (s-1) * ratioA K s^2 / 2) :
    MaxAM (pair 1 h) (uniform K) (uniform 1) single (pair 1 X) (pair s t) := by
  have hp : h * (ratioA K t^2 / 2) = ratioA K s^2 / 2 := by
    apply mul_left_cancel₀ (sub_pos.mpr hs).ne'
    linarith only [he]
  intro v hv
  apply network_upper (D := amD (uniform K)) (g := ratioA K s^2/2)
    hd.1.positive hd.1.prices hd.1.final.toFeasible hv.toFeasible
    (fun _ _ _ => am_falling hk)
  · intro i j hj
    exact am_support hk (hd.1.final.pos i) (hv.pos i)
      (fraction_le_one (hd.1.final.heat i) j hj) le_rfl
  · intro i
    cases i
    · simp only [grad, single, drops, marginal, temp, zero_mul, mul_zero, zero_add, sub_zero,
        mul_one, one_mul, add_zero, pair, uniform, amD, Bool.false_eq_true, if_false]
      change ratioA K t^2 / 2 * h = _
      exact (mul_comm _ h).trans hp
    · simp [grad, single, drops, marginal, temp, pair, uniform, amD, ratioA]

end Adjust
end

noncomputable section
namespace Adjust

variable {K d s t X h a P g : ℝ}

/-- The donor's inverse rate change can be made as large as necessary. -/
theorem donor_rate (hk : 0 < K) (hd : 0 < d) (ha : 0 < a) (hp : 0 < P)
    (hg : unitL K (blend a s) - unitL K 1 < g + a*P) :
    ∃ t, 0 < t ∧ t < 1 ∧ |arg (uniform K) false t| < d ∧
      unitL K (blend a s) - unitL K 1 < g + a * P * (2*t - 1) := by
  let u := unitL K (blend a s) - unitL K 1
  have h₁ : K/(K+d) < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hd])
  have h₂ : (u-g+a*P)/(2*a*P) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    unfold u
    linarith only [hg]
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt h₁ h₂)
  have h₃ := (le_max_left _ _).trans_lt ht
  have h₄ := (le_max_right _ _).trans_lt ht
  have h₅ : 0 < t := lt_trans (by positivity : 0 < K/(K+d)) h₃
  rw [div_lt_iff₀ (by positivity : 0 < K+d)] at h₃
  rw [div_lt_iff₀ (by positivity : 0 < 2*a*P)] at h₄
  unfold u at h₄
  refine ⟨t, h₅, ht', ?_, by linarith only [h₄]⟩
  change |K*(t-1)/t| < d
  rw [abs_lt, lt_div_iff₀ h₅, div_lt_iff₀ h₅]
  exact ⟨by linarith only [h₃],
    by linarith only [mul_pos hk (sub_pos.mpr ht'), mul_pos hd h₅]⟩

theorem donor_charge (hk : 0 < K) (ht : 0 < t) (ht' : t < 1)
    (ha : 0 < a) (hb : a ≤ 1) (hx : 0 < X) (hh : 0 < h)
    (he : X*h*(1-t)*ratioA K t^2 = 2*P) :
    X*h*(unitA K 1 - unitA K t) ≤ P ∧
    a*P*(2*t-1) ≤ X*h*(unitA K 1 - unitL K (blend a t)) := by
  have hr := ratioA_pos hk ht
  have h₁ := ratioA_strict hk ht ht'
  have h₂ := unitA_secant hk ht
  have h₃ : t * ratioA K t ≤ ratioA K 1 := by
    have h₄ := mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr ht') (ratioA_pos hk one_pos)) hr
    have h₅ : unitA K 1 = ratioA K 1 := one_mul _
    rw [h₅] at h₂
    change unitA K t ≤ _
    linarith only [h₄, h₂]
  have h₄ : (2*t-1)*ratioA K t^2 ≤ ratioA K 1^2 := by
    linarith only [sq_nonneg (ratioA K 1 - ratioA K t), mul_le_mul_of_nonneg_right h₃ hr.le]
  have h₅ := mul_pos (mul_pos hx hh) (sub_pos.mpr ht')
  constructor
  · linarith only [he, congrArg ((X*h) * ·) h₂,
      mul_lt_mul_of_pos_left h₁ (mul_pos h₅ hr)]
  · have h₆ := mul_le_mul_of_nonneg_left (unitL_upper hk (blend_pos_closed ha.le hb ht))
      (mul_pos hx hh).le
    apply le_trans _ h₆
    unfold blend
    linarith only [congrArg ((a*(2*t-1)) * ·) he, mul_le_mul_of_nonneg_left h₄ (mul_pos ha h₅).le]

/-- Choose the donor outlet so the endpoint marginal, multiplied by the
amount transferred, equals P. Control the two gains by explicit finite data. -/
theorem build_pair (hk : 0 < K) (hd : 0 < d) (hd' : d ≤ 2)
    (ha : 0 < a) (hb : a ≤ 1) (hs : 1 < s) (hsd : |arg (uniform K) true s| < d)
    (hp : 0 < P) (hg : unitL K (blend a s) - unitL K 1 < g + a*P) :
    ∃ t X h, PairOK K d (pair 1 h) (pair 1 X) (pair s t) ∧
    (s-1)*h*ratioA K t^2/2 = P ∧
    unitA K s - unitA K 1 - P ≤
      pairGain (am (uniform K)) (pair 1 h) (pair 1 X) (pair s t) ∧
    pairGain (lm (uniform K)) (pair 1 h) (pair 1 X) (move a (pair s t)) < g := by
  obtain ⟨t, ht, ht', htd, hg'⟩ := donor_rate hk hd ha hp hg
  let X := (s-1)/(1-t)
  let h := 2*P/((s-1)*ratioA K t^2)
  have h₁ := sub_pos.mpr hs
  have h₂ := sub_pos.mpr ht'
  have hr := ratioA_pos hk ht
  have hx : 0 < X := div_pos h₁ h₂
  have hh : 0 < h := by unfold h; positivity
  have hf : X*(1-t) = s-1 := div_mul_cancel₀ _ h₂.ne'
  have he : (s-1)*h*ratioA K t^2/2 = P := by unfold h; field_simp; ring
  have hp' : X*h*(1-t)*ratioA K t^2 = 2*P := by
    rw [mul_right_comm X h, hf]
    linarith only [he]
  obtain ⟨hA, hL⟩ := donor_charge hk ht ht' ha hb hx hh hp'
  refine ⟨t, X, h, pair_physics hk hd' hh hx hs ht hf hsd htd, he, ?_, ?_⟩
  · rw [pair_gain]
    exact sub_le_sub_left hA _
  · have hm : move a (pair s t) = pair (blend a s) (blend a t) := by
      funext i
      cases i <;> rfl
    rw [hm, pair_gain]
    change unitL K (blend a s) - unitL K 1 - X*h*(unitL K 1 - unitL K (blend a t)) < g
    rw [unitL_one hk] at hg' ⊢
    linarith only [hg', hL]

theorem receiving_gap (hk : 0 < K) (hd : 0 < d) (hd' : d ≤ 2)
    (ha : sharpAlpha K d < a) (hb : a ≤ 1) :
    ∃ s, 1 < s ∧ |arg (uniform K) true s| < d ∧
      unitL K (blend a s) - unitL K 1 < a*(unitA K s - unitA K 1) := by
  obtain ⟨s, hs, _, _, hsd, he⟩ := stage_failure (r := uniform K) (t := true) hk hd hd' ha hb
  refine ⟨s, hs, hsd, ?_⟩
  rw [unitL_one hk]
  change unitL K (blend a s) < (1-a) * unitA K 1 + a * unitA K s at he
  linarith only [he]

/-- Above the root a strictly improving AMTD proposal can strictly decrease
the exact heat recovery, even in a two-unit network. -/
theorem two_unit_reversal (hk : 0 < K) (hd : 0 < d) (hd' : d ≤ 2)
    (ha : sharpAlpha K d < a) (hb : a ≤ 1) :
    ∃ H x y, PairOK K d H x y ∧
      0 < pairGain (am (uniform K)) H x y ∧ pairGain (lm (uniform K)) H x (move a y) < 0 := by
  obtain ⟨s, hs, hsd, he⟩ := receiving_gap hk hd hd' ha hb
  have ha' := (sharpAlpha_bounds hk hd hd').1.trans ha
  have h₁ := receiver_target hk hs
  obtain ⟨P, hp, hp'⟩ := exists_between (max_lt (h₁.1.trans h₁.2)
    ((div_lt_iff₀ ha').mpr (by rw [mul_comm]; exact he)))
  have h₂ := (le_max_left _ _).trans_lt hp
  have h₃ := (div_lt_iff₀ ha').mp ((le_max_right _ _).trans_lt hp)
  obtain ⟨t, X, h, hOK, _, hA, hL⟩ := build_pair hk hd hd' ha' hb hs hsd h₂
    (g := 0) (by linarith only [h₃])
  exact ⟨_, _, _, hOK, (sub_pos.mpr hp').trans_le hA, hL⟩

/-- Even when the proposal maximizes AMTD on its strict domain, the
fractional guarantee itself fails above the root. -/
theorem two_unit_optimum (hk : 0 < K) (hd : 0 < d) (hd' : d ≤ 2)
    (ha : sharpAlpha K d < a) (hb : a ≤ 1) :
    ∃ H x y, PairOK K d H x y ∧ MaxAM H (uniform K) (uniform 1) single x y ∧
      0 < pairGain (am (uniform K)) H x y ∧
      pairGain (lm (uniform K)) H x (move a y) < a * pairGain (am (uniform K)) H x y := by
  obtain ⟨s, hs, hsd, he⟩ := receiving_gap hk hd hd' ha hb
  have ha' := (sharpAlpha_bounds hk hd hd').1.trans ha
  obtain ⟨hp, hp'⟩ := receiver_target hk hs
  obtain ⟨t, X, h, hOK, hE, hA, hL⟩ := build_pair hk hd hd' ha' hb hs hsd hp
    (g := a*(unitA K s - unitA K 1 - (s-1)*ratioA K s^2/2)) (by linarith only [he])
  exact ⟨_, _, _, hOK, pair_optimal hk hs hOK hE, (sub_pos.mpr hp').trans_le hA,
    hL.trans_le (mul_le_mul_of_nonneg_left hA ha'.le)⟩

theorem pair_bound (hk : 0 < K) (hd : 0 < d) (hd' : d ≤ 2)
    (ha : 0 ≤ a) (hc : a ≤ sharpAlpha K d) {H x y : Bool → ℝ} (h : PairOK K d H x y) :
    a * pairGain (am (uniform K)) H x y ≤ pairGain (lm (uniform K)) H x (move a y) := by
  have hg := sharp_guarantee h.1 hk (fun _ _ _ => le_rfl) hd hd' (by
    intro i j hj
    have hj' : j = i := List.mem_singleton.mp hj
    subst j
    exact le_trans (le_abs_self _) (h.2 i).le) ha hc
  have he := hg.improvement
  unfold pairGain
  unfold uniform at he ⊢
  have hn := hg.nominal
  unfold uniform at hn
  rw [hn] at he ⊢
  exact he

theorem nonloss_iff (hk : 0 < K) (hd : 0 < d) (hd' : d ≤ 2) (ha : 0 ≤ a) (hb : a ≤ 1) :
    (∀ H x y, PairOK K d H x y → 0 < pairGain (am (uniform K)) H x y →
      0 ≤ pairGain (lm (uniform K)) H x (move a y)) ↔ a ≤ sharpAlpha K d := by
  constructor
  · intro h
    apply le_of_not_gt
    intro h'
    obtain ⟨H, x, y, hOK, hA, hL⟩ := two_unit_reversal hk hd hd' h' hb
    exact (not_le_of_gt hL) (h H x y hOK hA)
  · intro h H x y hOK hA
    exact le_trans (mul_nonneg ha hA.le) (pair_bound hk hd hd' ha h hOK)

theorem optimum_fraction_iff (hk : 0 < K) (hd : 0 < d) (hd' : d ≤ 2) (ha : 0 ≤ a) (hb : a ≤ 1) :
    (∀ H x y, PairOK K d H x y → MaxAM H (uniform K) (uniform 1) single x y →
      0 < pairGain (am (uniform K)) H x y →
      a * pairGain (am (uniform K)) H x y ≤ pairGain (lm (uniform K)) H x (move a y)) ↔
      a ≤ sharpAlpha K d := by
  constructor
  · intro h
    apply le_of_not_gt
    intro h'
    obtain ⟨H, x, y, hOK, hmax, hA, hL⟩ := two_unit_optimum hk hd hd' h' hb
    exact (not_le_of_gt hL) (h H x y hOK hmax hA)
  · intro h H x y hOK _ _
    exact pair_bound hk hd hd' ha h hOK

end Adjust
end
