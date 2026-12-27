import Swing.Recovery

/-! A sharp comparator at T/2 and T for relative readout errors. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Equal

def k (e : ℝ) := (1+e)/(1-e)
def radius (e : ℝ) := (9*(k e)^3-8)/(9*(k e)^3+8)
def beta (e : ℝ) := 8/((1+e)*(9*(k e)^3+8))
def alpha (e : ℝ) := 3*k e*beta e

variable {e u v y m : ℝ}

theorem reform (hy : y ∈ OpenUnit) :
    tick 10 y = wave y*(1+y^10) ∧ tick 20 y = wave y*(1+y^10)^2 := by
  have hh : 0 < 1+y^10 := by have := hy.1; positivity
  constructor <;> unfold tick wave <;> field_simp
  ring

theorem k_eq (he : e < 1) : k e * (1-e) = 1+e := div_mul_cancel₀ _ (sub_pos.mpr he).ne'

theorem range (he : e ∈ Icc (0:ℝ) 0.05) :
    1 ≤ k e ∧ k e ≤ 21/19 ∧ 3*(k e)^2/2 ∈ Ioo (1:ℝ) 2 := by
  have hl : 0 < 1-e := by linarith [he.2]
  have h1 : 1 ≤ k e := (le_div_iff₀ hl).mpr (by linarith [he.1])
  have h2 : k e ≤ 21/19 := (div_le_iff₀ hl).mpr (by linarith [he.2])
  refine ⟨h1,h2,?_,?_⟩
  · nlinarith
  · have h := pow_le_pow_left₀ (by linarith : 0 ≤ k e) h2 2
    linarith

theorem signs (he : e ∈ Icc (0:ℝ) 0.05) : 0 < beta e ∧ 0 < alpha e := by
  have hk : 0 < k e := zero_lt_one.trans_le (range he).1
  have he0 := he.1
  have hb : 0 < beta e := by unfold beta; positivity
  exact ⟨hb,by unfold alpha; positivity⟩

theorem bounds (he : e ∈ Icc (0:ℝ) 0.05) (hu : u ∈ Icc (1:ℝ) 2) :
    1-radius e ≤ alpha e*(1-e)*u-beta e*(1+e)*u^2 ∧
    alpha e*(1+e)*u-beta e*(1-e)*u^2 ≤ 1+radius e := by
  have h := k_eq (show e < 1 by linarith [he.2])
  have hk : 0 < k e := zero_lt_one.trans_le (range he).1
  have he0 := he.1
  have hm : 0 < 1-e := by linarith [he.2]
  have hb := (signs he).1
  have hc : 1-radius e = 2*beta e*(1+e) := by
    rw [radius,beta]
    field_simp
    ring
  have ht : 1+radius e = beta e*(1-e)*(3*(k e)^2/2)^2 := by
    calc
      _ = 9/4*beta e*(1+e)*k e^3 := by
        rw [radius,beta]
        field_simp
        ring
      _ = _ := by linear_combination -(9/4)*beta e*k e^3*h
  constructor
  · rw [hc,alpha]
    have hg := mul_nonneg (show 0 ≤ beta e*(1+e) by positivity)
      (mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2))
    linarith only [hg,congrArg (fun t => beta e*u*t) h]
  · rw [ht,alpha]
    have hg := mul_nonneg (show 0 ≤ beta e*(1-e) by positivity)
      (sq_nonneg (u-3*(k e)^2/2))
    linarith only [hg,congrArg (fun t => beta e*k e*u*t) h]

theorem upper (he : e ∈ Icc (0:ℝ) 0.05) :
    band 10 20 e (alpha e) (beta e) (radius e) := by
  intro y hy
  have hu : 1+y^10 ∈ Icc (1:ℝ) 2 :=
    ⟨le_add_of_nonneg_right (pow_nonneg hy.1.le _),by
      linarith only [pow_le_one₀ hy.1.le hy.2.le (n:=10)]⟩
  obtain ⟨h1,h2⟩ := bounds he hu
  obtain ⟨h3,h4⟩ := reform hy
  rw [h3,h4]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h1 (wave_pos hy).le]
  · linarith only [mul_le_mul_of_nonneg_right h2 (wave_pos hy).le]

theorem point (hu : u ∈ Ioo (1:ℝ) 2) (hm : 0 < m) :
    ∃ L : Net, response L wave = m ∧ response L (tick 10) = m*u ∧
      response L (tick 20) = m*u^2 := by
  let y := (u-1)^(((10:ℕ):ℝ)⁻¹)
  have hh := sub_pos.mpr hu.1
  have hy : y ∈ OpenUnit :=
    ⟨Real.rpow_pos_of_pos hh _,Real.rpow_lt_one hh.le (by linarith [hu.2]) (by norm_num)⟩
  have he : 1+y^10 = u := by
    unfold y
    rw [Real.rpow_inv_natCast_pow hh.le (by decide)]
    ring
  have h := wave_pos hy
  refine ⟨single y (m/wave y) hy (div_pos hm h).le,?_,?_,?_⟩
  · rw [response_single,div_mul_cancel₀ _ h.ne']
  · rw [response_single,(reform hy).1,he,← mul_assoc,div_mul_cancel₀ _ h.ne']
  · rw [response_single,(reform hy).2,he,← mul_assoc,div_mul_cancel₀ _ h.ne']

end PulseThermal.Swing.Equal
