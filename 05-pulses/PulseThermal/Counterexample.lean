import PulseThermal.AllDuty

/-! A rational counterexample to extending either ordered pair into the
transition regime, with p = 1/2 and d = 2/3. A branch is parameterized by
z, its one-sixth-period decay, so that x = z^6. -/

noncomputable section
namespace PulseThermal.Example

def M : ℝ := 5832 / 15317
def N : ℝ := 8000 / 15317

theorem half_six {z : ℝ} (hz : 0 ≤ z) : (z^6 : ℝ) ^ (1/2 : ℝ) = z^3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz, show (↑(6:ℕ) : ℝ) * (1/2) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast]

theorem third_six {z : ℝ} (hz : 0 ≤ z) : (z^6 : ℝ) ^ (2/3 : ℝ) = z^4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz, show (↑(6:ℕ) : ℝ) * (2/3) = ↑(4:ℕ) by norm_num,
    Real.rpow_natCast]

theorem key {z : ℝ} (hz : z ∈ OpenUnit) :
    kernel (2/3) (z ^ 6) = (1 - z^4) / (1 - z^6) := by
  rw [kernel_formula (2/3) (pow_lt_one₀ hz.1.le hz.2 (by decide : 6 ≠ 0)).ne, third_six hz.1.le]

def left : PairRep (1/2) M N 0 where
  t := (9/10)^6
  w := 8000000/11166093
  ht := by constructor <;> norm_num
  hw := by constructor <;> norm_num
  first := by norm_num [M]
  second := by rw [half_six (by norm_num : (0:ℝ) ≤ 9/10), Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)]
               norm_num [N]

def right : PairRep (1/2) M N 1 where
  t := (2/3)^6
  w := 197559/291023
  ht := by constructor <;> norm_num
  hw := by constructor <;> norm_num
  first := by norm_num [M]
  second := by rw [half_six (by norm_num : (0:ℝ) ≤ 2/3), Real.one_rpow]
               norm_num [N]

def low : Law where
  n := 3
  x := ![0, (5/6)^6, 1]
  w := ![446337/1914625, 101150208/174230875, 259712/1393847]
  support i := by fin_cases i <;> constructor <;> norm_num
  positive i := by fin_cases i <;> norm_num
  mass := by simp only [Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
                         Matrix.cons_val_succ]; norm_num

def high : Law where
  n := 3
  x := ![(1/2)^6, (9/10)^6, (19/20)^6]
  w := ![3102318841/7743478716, 3083587125/9501257636, 3618392000/13166477883]
  support i := by fin_cases i <;> constructor <;> norm_num
  positive i := by fin_cases i <;> norm_num
  mass := by simp only [Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
                         Matrix.cons_val_succ]; norm_num

theorem fits_low : Fits low (1/2) M N := by
  constructor
  · simp only [Law.mean, Law.avg, low, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ, id_eq]
    norm_num [M]
  · simp only [Law.moment, Law.avg, low, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ]
    rw [half_six (by norm_num : (0:ℝ) ≤ 5/6), Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)]
    norm_num [N]

theorem fits_high : Fits high (1/2) M N := by
  constructor
  · simp only [Law.mean, Law.avg, high, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ, id_eq]
    norm_num [M]
  · simp only [Law.moment, Law.avg, high, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ]
    rw [half_six (by norm_num : (0:ℝ) ≤ 1/2), half_six (by norm_num : (0:ℝ) ≤ 9/10),
      half_six (by norm_num : (0:ℝ) ≤ 19/20)]
    norm_num [N]

theorem exact_break :
    Fits low (1/2) M N ∧ Fits high (1/2) M N ∧
    low.peak (2/3) < left.value (2/3) ∧ left.value (2/3) < right.value (2/3) ∧
    right.value (2/3) < high.peak (2/3) := by
  refine ⟨fits_low, fits_high, ?_⟩
  simp only [Law.peak, Law.avg, PairRep.value, left, right, low, high, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ]
  rw [kernel_zero (by norm_num : (0:ℝ) < 2/3), kernel_one,
    key (z := 5/6) (by constructor <;> norm_num), key (z := 9/10) (by constructor <;> norm_num),
    key (z := 2/3) (by constructor <;> norm_num), key (z := 1/2) (by constructor <;> norm_num),
    key (z := 19/20) (by constructor <;> norm_num)]
  norm_num

end PulseThermal.Example
