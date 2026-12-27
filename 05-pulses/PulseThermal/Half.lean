import PulseThermal.Physical

/-! Closed form at half duty. In dimensional variables X=Z(T/2), Y=Z(T),
H=periodic peak impedance, R=steady resistance. -/

noncomputable section
namespace PulseThermal
namespace Half

theorem unit : (1/2 : ℝ) ∈ OpenUnit := by constructor <;> norm_num

theorem square {x : ℝ} (hx : 0 ≤ x) : (x ^ (1/2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, show (1/2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]

theorem eval {x : ℝ} (hx : x ∈ UnitSeg) :
    kernel (1/2) x = 1 / (1 + x ^ (1/2 : ℝ)) := by
  by_cases h : x = 1
  · subst x
    norm_num
  rw [kernel_formula (1/2) h]
  have h0 := Real.rpow_nonneg hx.1 (1/2 : ℝ)
  rw [div_eq_div_iff (sub_ne_zero.mpr (Ne.symm h)) (by positivity)]
  linarith only [square hx.1]

theorem fast_value {m n : ℝ} (h : Feasible (1/2) m n) (a : PairRep (1/2) m n 0) :
    a.value (1/2) = 1 - n^2 / (m + n) := by
  have hn := h.hm.1.trans h.lower
  have hp := add_pos h.hm.1 hn
  have he := a.first
  have hf := a.second
  rw [Real.zero_rpow unit.1.ne', mul_zero, zero_add] at hf
  rw [mul_zero, zero_add] at he
  rw [PairRep.value, kernel_zero unit.1, eval (Set.Ioo_subset_Icc_self a.ht)]
  have hq := Real.rpow_pos_of_pos a.ht.1 (1/2 : ℝ)
  have hp1 : 1 + a.t ^ (1/2 : ℝ) ≠ 0 := by positivity
  conv_rhs => simp only [← he, ← hf]
  have H : 0 < a.w * a.t + a.w * a.t ^ (1/2 : ℝ) := by rw [he, hf]; exact hp
  have ha := square a.ht.1.le
  field_simp
  linear_combination a.w^2 * a.t ^ (1/2 : ℝ) * ha

theorem slow_value {m n : ℝ} (h : Feasible (1/2) m n) (b : PairRep (1/2) m n 1) :
    b.value (1/2) = 1/2 + (1 - n)^2 / (2 * (1 - m)) := by
  have he := b.first
  have hf := b.second
  rw [Real.one_rpow] at hf
  rw [PairRep.value, kernel_one, eval (Set.Ioo_subset_Icc_self b.ht)]
  have hq := Real.rpow_pos_of_pos b.ht.1 (1/2 : ℝ)
  have hp1 : 1 + b.t ^ (1/2 : ℝ) ≠ 0 := by positivity
  have hp := sub_pos.mpr h.hm.2
  conv_rhs => simp only [← he, ← hf]
  have H : 0 < 1 - ((1 - b.w) * 1 + b.w * b.t) := by rw [he]; exact hp
  rw [add_comm (1/2 : ℝ), ← sub_eq_iff_eq_add, eq_div_iff (by positivity)]
  have ha := square b.ht.1.le
  field_simp
  linear_combination 4 * (b.w^2 * (1 - b.t ^ (1/2 : ℝ))) * ha

/-- Sharpness witnesses and the universal pair of inequalities. -/
theorem sharp {m n : ℝ} (h : Feasible (1/2) m n) :
    (∃ lo hi : Law, Fits lo (1/2) m n ∧ Fits hi (1/2) m n ∧
      lo.peak (1/2) = 1/2 + (1-n)^2/(2*(1-m)) ∧ hi.peak (1/2) = 1 - n^2/(m+n)) ∧
    (∀ μ : Law, Fits μ (1/2) m n →
      1/2 + (1-n)^2/(2*(1-m)) ≤ μ.peak (1/2) ∧ μ.peak (1/2) ≤ 1 - n^2/(m+n)) := by
  obtain ⟨a, _, _⟩ := left_exists unit h
  obtain ⟨b, _, _⟩ := right_exists unit h
  obtain ⟨hi, hi1, hi2, hv⟩ := a.witness ⟨le_rfl, zero_le_one⟩
  obtain ⟨lo, lo1, lo2, lv⟩ := b.witness ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨lo, hi, ⟨lo1, lo2⟩, ⟨hi1, hi2⟩, (lv _).trans (slow_value h b),
    (hv _).trans (fast_value h a)⟩, fun μ hμ => ?_⟩
  rw [← slow_value h b, ← fast_value h a]
  exact short_bounds unit unit le_rfl a b μ hμ.1 hμ.2

def lower (R X Y : ℝ) := R / 2 + X^2 / (2 * Y)
def upper (R X Y : ℝ) := R - (R - X)^2 / (2 * R - X - Y)

/-- Engineering interface with unnormalized thermal impedances. -/
theorem dimensional (μ : Law) (hμ : μ.Physical) {R X Y H : ℝ} (hR : 0 < R)
    (hX : X = R * μ.step (1/2)) (hY : Y = R * μ.step 1) (hH : H = R * μ.peak (1/2)) :
    lower R X Y ≤ H ∧ H ≤ upper R X Y := by
  have h := Law.feasible unit hμ
  obtain ⟨hl, hu⟩ := (sharp h).2 μ ⟨rfl, rfl⟩
  rw [hX, hY, hH, Law.step_one, Law.step_eq]
  have h1 := sub_pos.mpr h.hm.2
  have h2 := add_pos h.hm.1 (h.hm.1.trans h.lower)
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hR.le)
    unfold lower
    field_simp
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left hu hR.le) (le_of_eq ?_)
    unfold upper
    rw [show 2*R - R*(1 - μ.moment (1/2)) - R*(1 - μ.mean) = R*(μ.mean + μ.moment (1/2)) by ring]
    field_simp
    ring

end Half
end PulseThermal
