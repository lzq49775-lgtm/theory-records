import ExtremeBoxes
import ExtremeGlobal

/-! Proof of the numerical enclosure for the unique unrestricted maximum.
No external solver or floating-point computation enters these proofs. -/
namespace Outlet.Extreme
open Real

theorem critical_positive : 0 < critical 1.274510419457473674464 := by
  let b : ℝ := 1.274510419457473674464
  have ha : 0.2795678056801732678059665 < exp (-b) ∧
      exp (-b) < 0.2795678056801732678059670 := by
    apply shift_exp_band exp_rise_center (a := -b) (b := -b) ⟨le_rfl, le_rfl⟩ <;>
      norm_num [b]
  let t := b/(1-exp (-b))
  have ht : 1.7690914280430823502045007 < t ∧ t < 1.7690914280430823502045020 := by
    apply theta_band ha (s := b) (t := b) ⟨le_rfl, le_rfl⟩ <;> norm_num [b]
  have he : 2.1578048419100709515180681 < exp (t-1) ∧
      exp (t-1) < 2.1578048419100709515180713 := by
    apply shift_exp_band exp_delta_center
      ⟨sub_le_sub_right ht.1.le 1, sub_le_sub_right ht.2.le 1⟩ <;> norm_num
  exact lt_trans (by norm_num) (sign_band ha ht he (by norm_num) (by norm_num) (by norm_num)).1

theorem critical_negative : critical 1.274510419457473674465 < 0 := by
  let b : ℝ := 1.274510419457473674465
  have ha : 0.2795678056801732678056869 < exp (-b) ∧
      exp (-b) < 0.2795678056801732678056874 := by
    apply shift_exp_band exp_rise_center (a := -b) (b := -b) ⟨le_rfl, le_rfl⟩ <;>
      norm_num [b]
  let t := b/(1-exp (-b))
  have ht : 1.7690914280430823502052022 < t ∧ t < 1.7690914280430823502052035 := by
    apply theta_band ha (s := b) (t := b) ⟨le_rfl, le_rfl⟩ <;> norm_num [b]
  have he : 2.1578048419100709515195818 < exp (t-1) ∧
      exp (t-1) < 2.1578048419100709515195850 := by
    apply shift_exp_band exp_delta_center
      ⟨sub_le_sub_right ht.1.le 1, sub_le_sub_right ht.2.le 1⟩ <;> norm_num
  exact lt_trans (sign_band ha ht he (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

theorem critical_window {b : ℝ} (hl : 1.274510419457473674464 < b)
    (hu : b < 1.274510419457473674465) :
    0.720432194319826732194 < 1-exp (-b) ∧ 1-exp (-b) < 0.720432194319826732195 ∧
    0.06990551024253262762 < bound (1-exp (-b)) ∧
    bound (1-exp (-b)) < 0.06990551024253262763 := by
  have ha : 0.2795678056801732678056869 < exp (-b) ∧
      exp (-b) < 0.2795678056801732678059670 := by
    apply shift_exp_band exp_rise_center ⟨neg_le_neg hu.le, neg_le_neg hl.le⟩ <;> norm_num
  let t := b/(1-exp (-b))
  have ht : 1.7690914280430823502038141 < t ∧ t < 1.7690914280430823502058901 := by
    apply theta_band ha ⟨hl.le,hu.le⟩ <;> norm_num
  have he : 2.1578048419100709515165865 < exp (t-1) ∧
      exp (t-1) < 2.1578048419100709515210665 := by
    apply shift_exp_band exp_delta_center
      ⟨sub_le_sub_right ht.1.le 1, sub_le_sub_right ht.2.le 1⟩ <;> norm_num
  have h := gain_band ha ht he (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [bound_reparam]
  exact ⟨by linarith only [ha.2], by linarith only [ha.1],
    lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩

theorem unique_peak_decimal :
    ∃ r : ℝ, 0.720432194319826732194 < r ∧ r < 0.720432194319826732195 ∧
      0.06990551024253262762 < bound r ∧ bound r < 0.06990551024253262763 ∧
      ∀ z : ℝ, 0 < z → z < 1 → z ≠ r → bound z < bound r := by
  obtain ⟨b,hl,hu,hz,_⟩ := global_peak 1.274510419457473674464 1.274510419457473674465
    (by norm_num) (by norm_num) critical_positive critical_negative
  obtain ⟨a,c,d,e⟩ := critical_window hl hu
  exact ⟨1-exp (-b),a,c,d,e,peak_of_critical_r (lt_trans (by norm_num) hl) hz⟩

end Outlet.Extreme
