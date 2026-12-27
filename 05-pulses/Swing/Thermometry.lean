import Swing.Frontier

/-! Relative risk and the thermometer resolution limit. -/
noncomputable section
namespace PulseThermal.Swing.Cycle.Thermo

variable {n : ℕ} {d l a b : ℝ} {F : Est n}

def radius (n : ℕ) (d l : ℝ) :=
  (l + 2*d*(gain n-1))/(gain n*l + 2*d*(gain n-1))

theorem optimal (hn : 0 < n) (hd : 0 ≤ d) (hl : 0 ≤ l) (ht : 0 < l+d) :
    guard n d l (radius n d l) 0 (affine n d (radius n d l) 0) ∧
    ∀ (a : ℝ) F, guard n d l a 0 F → radius n d l ≤ a := by
  have hc := gain_gt hn
  have hp := sub_pos.mpr hc
  have hd0 : 0 < gain n*l + 2*d*(gain n-1) := by
    rcases hd.eq_or_lt with h|h
    · rw [← h] at ht ⊢
      simpa using mul_pos (zero_lt_one.trans hc) (show 0 < l by simpa using ht)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (zero_le_one.trans hc.le) hl)
        (mul_pos (by positivity) hp)
  have h1 : radius n d l ≤ 1 := by
    rw [radius,div_le_iff₀ hd0]
    linarith only [mul_le_mul_of_nonneg_right hc.le hl]
  have h2 : 1 ≤ radius n d l * gain n := by
    rw [radius,div_mul_eq_mul_div,le_div_iff₀ hd0]
    linarith only [mul_nonneg hd (sq_nonneg (gain n-1))]
  have h3 : limitLine n d (radius n d l) l = 0 := by
    have h := div_mul_cancel₀ (l+2*d*(gain n-1)) hd0.ne'
    rw [limitLine,radius]
    linarith only [h]
  refine ⟨achievability hn h1 h2 (by simp only [h3,zero_mul,le_refl]),?_⟩
  intro a F hf
  have h := intercept hn hd hl hf
  rw [limitLine] at h
  rw [radius,div_le_iff₀ hd0]
  linarith only [h]

theorem resolution (hn : 0 < n) (hd : 0 < d) (hf : guard n d 0 a 0 F) : 1 ≤ a := by
  have h := (optimal hn hd.le le_rfl (by simpa using hd : 0 < 0+d)).2 a F hf
  have hp : 0 < 2*d*(gain n-1) := mul_pos (by positivity) (sub_pos.mpr (gain_gt hn))
  simpa only [radius,zero_add,mul_zero,div_self hp.ne'] using h

theorem ideal (hn : 0 < n) :
    guard n 0 0 (1/gain n) 0 (affine n 0 (1/gain n) 0) ∧
      ∀ a F, guard n 0 0 a 0 F → 1/gain n ≤ a := by
  have h := gain_gt hn
  have hc := zero_lt_one.trans h
  have eq := div_mul_cancel₀ 1 hc.ne'
  refine ⟨achievability hn ((div_le_iff₀ hc).mpr (by simpa using h.le)) eq.ge
    (by simp [limitLine]),?_⟩
  intro a F hf
  exact (div_le_iff₀ hc).mpr (slope hn le_rfl le_rfl hf)

theorem two_cycle_frontier (hd : 0 ≤ d) (ha : a ≤ 1) :
    (∃ F, guard 4 d 0 a b F) ↔ 1/577 ≤ a ∧ 2*d*(1-a) ≤ b := by
  rw [frontier (by decide) hd le_rfl ha,limitLine,gain_four]
  constructor
  · rintro ⟨h,k⟩
    constructor <;> linarith only [h,k]
  · rintro ⟨h,k⟩
    constructor <;> linarith only [h,k]

end PulseThermal.Swing.Cycle.Thermo
