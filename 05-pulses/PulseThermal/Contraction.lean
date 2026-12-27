import PulseThermal.Half

/-! At half duty, the second reading contracts the *conditional* ambiguity
by the best possible uniform factor, for every value of the first reading. -/

noncomputable section
open Set
namespace PulseThermal.Half

def W1 (n : ℝ) := 1 - n / 2 - 1 / (1 + n)
def W2 (m n : ℝ) := (1 - n ^ 2 / (m + n)) - (1 / 2 + (1 - n) ^ 2 / (2 * (1 - m)))
def r := Real.sqrt 2
def factor := 3 - 2 * r
def ridge (n : ℝ) := (r * n - n * (1 - n)) / (r * n + 1 - n)

theorem r_sq : r^2 = 2 := Real.sq_sqrt (by norm_num)
theorem r_bounds : 1 < r ∧ r < 2 := by
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  constructor <;> nlinarith [r_sq]

theorem factor_bounds : 0 < factor ∧ factor < 1 := by
  unfold factor
  constructor
  · nlinarith [r_sq, r_bounds.1]
  · linarith [r_bounds.1]

theorem one_bounds {μ : Law} {n : ℝ} (hn : n ∈ OpenUnit) (he : μ.moment (1/2) = n) :
    1 / (1 + n) ≤ μ.peak (1/2) ∧ μ.peak (1/2) ≤ 1 - n / 2 := by
  have hn1 := add_pos zero_lt_one hn.1
  let f := fun x : ℝ => 1 / (1 + n) - ((1 + n)^2)⁻¹ * (x ^ (1/2 : ℝ) - n)
  have hl (x : ℝ) (hx : x ∈ UnitSeg) : f x ≤ kernel (1/2) x := by
    have hq := add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg hx.1 (1/2 : ℝ))
    have ht : kernel (1/2) x - f x =
        (x ^ (1/2 : ℝ) - n)^2 / ((1 + x ^ (1/2 : ℝ)) * (1 + n)^2) := by
      rw [eval hx]
      unfold f
      field_simp
      ring
    rw [← sub_nonneg, ht]
    positivity
  have hu (x : ℝ) (hx : x ∈ UnitSeg) : kernel (1/2) x ≤ 1 - (1/2) * x ^ (1/2 : ℝ) := by
    have hq := Real.rpow_nonneg hx.1 (1/2 : ℝ)
    have hq' := Real.rpow_le_one hx.1 hx.2 unit.1.le
    have ht := add_pos_of_pos_of_nonneg zero_lt_one hq
    rw [eval hx, div_le_iff₀ ht]
    nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq')]
  have h1 := μ.avg_mono hl
  have h2 := μ.avg_mono hu
  unfold f at h1
  simp only [Law.avg_sub, Law.avg_const, Law.avg_scale] at h1
  rw [Law.avg_sub, Law.avg_const, Law.avg_scale] at h2
  unfold Law.moment at he
  rw [he] at h1 h2
  unfold Law.peak
  constructor
  · simpa only [sub_self, mul_zero, sub_zero] using h1
  · linarith only [h2]

theorem one_sharp {n : ℝ} (hn : n ∈ OpenUnit) :
    ∃ l u : Law, l.moment (1/2) = n ∧ u.moment (1/2) = n ∧
      l.peak (1/2) = 1/(1+n) ∧ u.peak (1/2) = 1-n/2 := by
  have hn2 : n^2 ∈ UnitSeg := ⟨sq_nonneg n, pow_le_one₀ hn.1.le hn.2.le⟩
  have h0 : (0:ℝ) ∈ UnitSeg := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ UnitSeg := ⟨zero_le_one, le_rfl⟩
  have hs : (n^2) ^ (1/2 : ℝ) = n := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn.1.le, show (2:ℝ)*(1/2)=1 by norm_num, Real.rpow_one]
  refine ⟨Law.pair hn2 hn2 h0, Law.pair h0 h1 (Ioo_subset_Icc_self hn), ?_, ?_, ?_, ?_⟩
  · rw [Law.moment, Law.pair_avg]
    rw [hs]
    ring
  · rw [Law.moment, Law.pair_avg]
    simp [Real.zero_rpow unit.1.ne']
  · rw [Law.peak, Law.pair_avg, eval hn2, hs]
    ring
  · rw [Law.peak, Law.pair_avg, kernel_zero unit.1, kernel_one]
    ring

theorem W1_pos {n : ℝ} (hn : n ∈ OpenUnit) : 0 < W1 n := by
  unfold W1
  have h := hn.1
  have ht : 1 / (1 + n) < 1 - n / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hn.1 (sub_pos.mpr hn.2)]
  exact sub_pos.mpr ht

theorem W1_ceiling {n : ℝ} (hn : n ∈ OpenUnit) :
    factor/2 - W1 n = (n - (r - 1))^2 / (2 * (1 + n)) := by
  have hn0 := hn.1
  unfold W1 factor
  field_simp
  ring_nf
  rw [r_sq]
  ring

theorem gap_identity {m n : ℝ} (h : Feasible (1/2) m n) :
    factor * W1 n - W2 m n =
    (r * n * (1 - m) - (1 - n) * (m + n))^2 / (2 * (1 + n) * (m + n) * (1 - m)) := by
  have hm := h.hm.1
  have hn := hm.trans h.lower
  have h1 := sub_pos.mpr h.hm.2
  unfold factor W1 W2
  field_simp
  ring_nf
  rw [r_sq]
  ring

theorem contraction {m n : ℝ} (h : Feasible (1/2) m n) :
    W2 m n ≤ factor * W1 n := by
  have hm := h.hm.1
  have hn := hm.trans h.lower
  have h1 := sub_pos.mpr h.hm.2
  rw [← sub_nonneg, gap_identity h]
  positivity

theorem ridge_feasible {n : ℝ} (hn : n ∈ OpenUnit) : Feasible (1/2) (ridge n) n := by
  have h0 := hn.1
  have h1 := sub_pos.mpr hn.2
  have hr := r_bounds
  have hd : 0 < r*n + 1 - n := by linarith [mul_pos (lt_trans zero_lt_one hr.1) h0]
  have hlow : n^2 < ridge n := by
    rw [ridge, lt_div_iff₀ hd]
    linarith only [mul_pos (mul_pos h0 h1) (mul_pos (add_pos zero_lt_one h0) (sub_pos.mpr hr.1))]
  have hhigh : ridge n < n := by
    rw [ridge, div_lt_iff₀ hd]
    linarith only [mul_pos (mul_pos h0 h1) (sub_pos.mpr hr.2)]
  have hm := (sq_nonneg n).trans_lt hlow
  refine ⟨⟨hm, hhigh.trans hn.2⟩, hhigh, ?_⟩
  have hq := Real.rpow_nonneg hm.le (1/2 : ℝ)
  nlinarith [square hm.le]

theorem ridge_exact {n : ℝ} (hn : n ∈ OpenUnit) : W2 (ridge n) n = factor * W1 n := by
  have h0 := hn.1
  have hr := r_bounds
  have hd : 0 < r*n + 1 - n := by linarith [mul_pos (lt_trans zero_lt_one hr.1) h0, hn.2]
  have he : r * n * (1 - ridge n) - (1 - n) * (ridge n + n) = 0 := by
    unfold ridge
    field_simp
    ring
  have hg := gap_identity (ridge_feasible hn)
  rw [he, zero_pow (by decide : 2 ≠ 0), zero_div] at hg
  exact (sub_eq_zero.mp hg).symm

/-- Every fixed first reading has exactly this worst fractional ambiguity.
The equality case also has actual compact supporting spectra by `sharp`. -/
theorem optimal_factor {n : ℝ} (hn : n ∈ OpenUnit) :
    (∀ m, Feasible (1/2) m n → W2 m n ≤ factor * W1 n) ∧
    (∃ m, Feasible (1/2) m n ∧ W2 m n = factor * W1 n) ∧
    (∀ c : ℝ, (∀ m, Feasible (1/2) m n → W2 m n ≤ c * W1 n) → factor ≤ c) := by
  refine ⟨fun _ h => contraction h, ⟨ridge n, ridge_feasible hn, ridge_exact hn⟩, ?_⟩
  intro c h
  have hc := h _ (ridge_feasible hn)
  rw [ridge_exact hn] at hc
  exact le_of_mul_le_mul_right hc (W1_pos hn)

/-- Global minimax width of the two-reading ambiguity interval. -/
theorem minimax_width :
    (∀ m n, Feasible (1/2) m n → W2 m n ≤ factor^2 / 2) ∧
    (∃ m n, Feasible (1/2) m n ∧ W2 m n = factor^2 / 2) := by
  constructor
  · intro m n h
    have hn : n ∈ OpenUnit :=
      ⟨h.hm.1.trans h.lower, h.upper.trans_lt (Real.rpow_lt_one h.hm.1.le h.hm.2 unit.1)⟩
    have ht := W1_ceiling hn
    have h0 := hn.1
    have hw : W1 n ≤ factor / 2 := sub_nonneg.mp (ht.symm ▸
      (by positivity : 0 ≤ (n - (r - 1))^2 / (2 * (1 + n))))
    exact (contraction h).trans ((mul_le_mul_of_nonneg_left hw factor_bounds.1.le).trans_eq (by ring))
  · have hn : r - 1 ∈ OpenUnit := ⟨sub_pos.mpr r_bounds.1, by linarith [r_bounds.2]⟩
    refine ⟨_, _, ridge_feasible hn, ?_⟩
    have hc := W1_ceiling hn
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at hc
    rw [ridge_exact hn, ← sub_eq_zero.mp hc]
    ring

end PulseThermal.Half
