import Swing.Network

/-! A second observation protocol. The pulse train starts cold. A reading
is the signed change across a complete heating or cooling segment. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Cycle

def signal (y : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => y^10*signal y k + (1-y^10)*((1+(-1:ℝ)^k)/2)

def shape (k : ℕ) (u : ℝ) := 1-(-u)^(k+1)
def motion (k : ℕ) (y : ℝ) := wave y * shape k (y^10)
def amplitude (L : Net) := response L wave
def reading (L : Net) (k : ℕ) := response L (motion k)
def temperature (L : Net) (k : ℕ) := response L (fun y => signal y k)

variable {y u : ℝ}

theorem half_power (hy : y ∈ OpenUnit) : (y^20)^(1/2:ℝ) = y^10 := by
  have h := tick_eq 10 hy
  rw [show ((10:ℕ):ℝ)/20=1/2 by norm_num] at h
  unfold step tick at h
  linarith only [h]

theorem on_step (hy : y ∈ OpenUnit) (k : ℕ) :
    signal y (2*k+1) = heating (y^20) (1/2) (signal y (2*k)) := by
  rw [signal,heating,half_power hy,pow_mul]
  norm_num
  ring

theorem off_step (hy : y ∈ OpenUnit) (k : ℕ) :
    signal y (2*k+1+1) = cooling (y^20) (1/2) (signal y (2*k+1)) := by
  rw [signal,cooling,half_power hy,pow_succ (-1:ℝ),pow_mul]
  norm_num
  ring

theorem motion_eq (hy : y ∈ OpenUnit) (k : ℕ) :
    (-1:ℝ)^k * (signal y (k+1) - signal y k) = motion k y := by
  have hp : 0 < 1+y^10 := by have := hy.1; positivity
  induction k with
  | zero =>
    norm_num [signal,motion,wave,shape]
    field_simp
  | succ k ih =>
    have sq : (-1:ℝ)^k*(-1)^k=1 := by rw [← mul_pow]; norm_num
    have h : (-1:ℝ)^(k+1)*(signal y (k+1+1)-signal y (k+1)) =
        1-y^10 - y^10*motion k y := by
      rw [← ih]
      have hk : signal y (k+1) = y^10*signal y k + (1-y^10)*((1+(-1:ℝ)^k)/2) := rfl
      rw [signal,hk,pow_succ (-1:ℝ)]
      linear_combination (1-y^10)*sq
    rw [h,motion,motion,wave,shape,shape,pow_succ (-y^10) (k+1)]
    field_simp
    ring

theorem reading_eq (L : Net) (k : ℕ) :
    reading L k = (-1:ℝ)^k * (temperature L (k+1) - temperature L k) := by
  rw [reading,temperature,temperature,← response_sub,← response_mul]
  exact response_ext L fun _ hy => (motion_eq hy k).symm

theorem shape_pos (hu : u ∈ OpenUnit) (k : ℕ) : 0 < shape k u := by
  apply sub_pos.mpr
  have h : |(-u)^(k+1)| < 1 := by
    rw [abs_pow,abs_neg,abs_of_pos hu.1]
    exact pow_lt_one₀ hu.1.le hu.2 (by omega)
  exact (abs_lt.mp h).2

theorem shape_bound (hu : u ∈ OpenUnit) (k : ℕ) : shape k u ≤ 1+u := by
  have hp : |(-u)^(k+1)| ≤ u := by
    rw [abs_pow,abs_neg,abs_of_pos hu.1,pow_succ]
    exact mul_le_of_le_one_left hu.1.le (pow_le_one₀ hu.1.le hu.2.le)
  unfold shape
  linarith only [(abs_le.mp hp).1]

theorem reading_nonneg (L : Net) (k : ℕ) : 0 ≤ reading L k := by
  refine response_nonneg L (motion k) fun y hy =>
    (mul_pos (wave_pos hy) (shape_pos ?_ k)).le
  exact ⟨pow_pos hy.1 _,pow_lt_one₀ hy.1.le hy.2 (by decide)⟩

theorem atom (hu : u ∈ OpenUnit) {w : ℝ} (hw : 0 ≤ w) :
    ∃ L : Net, amplitude L = w ∧ ∀ k, reading L k = w*shape k u := by
  let y := u^(((10:ℕ):ℝ)⁻¹)
  have hy : y ∈ OpenUnit :=
    ⟨Real.rpow_pos_of_pos hu.1 _,Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩
  have he : y^10=u := Real.rpow_inv_natCast_pow hu.1.le (by decide)
  have h := wave_pos hy
  refine ⟨single y (w/wave y) hy (div_nonneg hw h.le),?_,?_⟩
  · rw [amplitude,response_single,div_mul_cancel₀ _ h.ne']
  · intro k
    rw [reading,response_single,motion,he,← mul_assoc,div_mul_cancel₀ _ h.ne']

def fits (n : ℕ) (e d : ℝ) (x : Fin n → ℝ) (L : Net) :=
  0 < amplitude L ∧
    ∀ k : Fin n, |x k - reading L k| ≤ e*reading L k + d*amplitude L

def safe (n : ℕ) (e d r : ℝ) (E : (Fin n → ℝ) → ℝ) :=
  ∀ L x, fits n e d x L → |E x - amplitude L| ≤ r*amplitude L

theorem thermometer {L : Net} {η : ℝ} {n : ℕ} (t : ℕ → ℝ) (base : ℝ)
    (h : ∀ k ≤ n, |t k - (base + temperature L k)| ≤ η) (k : Fin n) :
    |(-1:ℝ)^(k:ℕ)*(t ((k:ℕ)+1)-t k) - reading L k| ≤ 2*η := by
  rw [reading_eq,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have ha := abs_le.mp (h ((k:ℕ)+1) k.isLt)
  have hb := abs_le.mp (h k k.isLt.le)
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

end PulseThermal.Swing.Cycle
