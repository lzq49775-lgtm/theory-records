import Swing.DriftPenalty
import Mathlib.Tactic.IntervalCases

/-! Explicit two-cycle bound and an exact minimum-length example, at an
independently specified 20 K swing floor and 0.1 K endpoint tolerance. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Cycle.Drift

theorem four_bound {A : Net} {t : ℕ → ℝ} {d : ℝ} (h : sees 4 d A t) :
    |(-32*t 0 + 192*t 1 - 416*t 2 + 384*t 3 - 128*t 4)/577 - amplitude A| ≤
      (amplitude A + 1152*d)/577 := by
  obtain ⟨c,m,hc⟩ := h
  let v := fun k : ℕ => t k-m*(k:ℝ)
  have hv : ∀ k ≤ 4, |v k-(c+temperature A k)| ≤ d := by
    intro k hk
    unfold v
    rw [show t k - m*(k:ℝ) - (c+temperature A k) = t k-(c+m*(k:ℝ)+temperature A k) by ring]
    exact hc k hk
  have he : -32*v 0+192*v 1-416*v 2+384*v 3-128*v 4 =
      -32*t 0+192*t 1-416*t 2+384*t 3-128*t 4 := by
    unfold v
    push_cast
    ring
  rw [← he]
  exact two_cycles A v c hv

theorem two_cycle_cost :
    Thermo.radius 4 0.1 20 = 169/14569 ∧
    solves 4 0.1 20 (Thermo.radius 4 0.1 20)
      (Thermo.affine 4 0.1 (Thermo.radius 4 0.1 20) 0) := by
  constructor
  · norm_num [Thermo.radius,gain_four]
  · exact even_optimal (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem minimum_six :
    (∃ F, safe 6 0.1 20 0.01 F) ∧
      ∀ n, 0 < n → n < 6 → ¬ ∃ F, safe n 0.1 20 0.01 F := by
  constructor
  · have hp := (even_optimal (n:=6) (d:=0.1) (l:=20) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)).1
    have he : Thermo.radius 6 0.1 20 ≤ 0.01 := by
      norm_num [Thermo.radius,gain,H_step,H_one,H_zero]
    refine ⟨Thermo.affine 6 0.1 (Thermo.radius 6 0.1 20) 0,?_⟩
    intro A ha hl t ht
    exact (hp A ha hl t ht).trans (mul_le_mul_of_nonneg_right he ha.le)
  · rintro n hn hk ⟨F,hF⟩
    have he := (Thermo.optimal hn (d:=0.1) (l:=20) (by norm_num) (by norm_num)
      (by norm_num)).2 _ _ (forget hF)
    interval_cases n <;> norm_num [Thermo.radius,gain,H_step,H_one,H_zero] at he

end PulseThermal.Swing.Cycle.Drift
