import PulseThermal.Contraction

/-! Exact ambiguity under bounded error of the second observation, keeping
the first observation and the DC normalization fixed. -/

noncomputable section
open Set
namespace PulseThermal.Half

def lo (m n : ℝ) := 1/2 + (1-n)^2/(2*(1-m))
def hi (m n : ℝ) := 1 - n^2/(m+n)
def noisyWidth (a b n : ℝ) := hi b n - lo a n

theorem feasible_between {a b m n : ℝ} (ha : Feasible (1/2) a n)
    (hb : Feasible (1/2) b n) (hm : m ∈ Icc a b) : Feasible (1/2) m n :=
  ⟨⟨ha.hm.1.trans_le hm.1, hm.2.trans_lt hb.hm.2⟩, hm.2.trans_lt hb.lower,
    ha.upper.trans (Real.rpow_le_rpow ha.hm.1.le hm.1 unit.1.le)⟩

theorem interval_sharp {a b n : ℝ} (ha : Feasible (1/2) a n)
    (hb : Feasible (1/2) b n) (_hab : a ≤ b) :
    (∀ μ : Law, μ.mean ∈ Icc a b → μ.moment (1/2) = n →
      lo a n ≤ μ.peak (1/2) ∧ μ.peak (1/2) ≤ hi b n) ∧
    (∃ l u : Law, Fits l (1/2) a n ∧ Fits u (1/2) b n ∧
      l.peak (1/2) = lo a n ∧ u.peak (1/2) = hi b n) := by
  constructor
  · intro μ hm hn
    have h := feasible_between ha hb hm
    obtain ⟨hl, hu⟩ := (sharp h).2 μ ⟨rfl, hn⟩
    constructor
    · refine le_trans ?_ hl
      unfold lo
      apply add_le_add_left
      exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (sub_pos.mpr h.hm.2))
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hm.1 _) (by norm_num))
    · refine le_trans hu ?_
      exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (add_pos h.hm.1
        (h.hm.1.trans h.lower)) (add_le_add_right hm.2 _)) _
  · obtain ⟨l, _, hl, _, he, _⟩ := (sharp ha).1
    obtain ⟨_, u, _, hu, _, hf⟩ := (sharp hb).1
    exact ⟨l, u, hl, hu, he, hf⟩

/-- Completing the square for a noisy second measurement. -/
theorem noise_gap {a b n : ℝ} (ha : Feasible (1/2) a n) (hb : Feasible (1/2) b n) :
    1/2 - (r*n + (1-n))^2 / (2*((b+n)+(1-a))) - noisyWidth a b n =
      (r*n*(1-a) - (1-n)*(b+n))^2 / (2*((b+n)+(1-a))*(b+n)*(1-a)) := by
  have hn := ha.hm.1.trans ha.lower
  have hb0 := hb.hm.1
  have ha1 := sub_pos.mpr ha.hm.2
  unfold noisyWidth hi lo
  field_simp
  ring_nf
  rw [r_sq]
  ring

theorem width_control {a b n ε : ℝ} (ha : Feasible (1/2) a n)
    (hb : Feasible (1/2) b n) (hab : a ≤ b) (hw : b - a ≤ 2*ε) :
    noisyWidth a b n ≤ factor * W1 n + ε := by
  have hn : n ∈ OpenUnit :=
    ⟨ha.hm.1.trans ha.lower, hb.upper.trans_lt (Real.rpow_lt_one hb.hm.1.le hb.hm.2 unit.1)⟩
  have hpos := hn.1
  have hb0 := hb.hm.1
  have ha1 := sub_pos.mpr ha.hm.2
  have hgap := noise_gap ha hb
  have hle : noisyWidth a b n ≤ 1/2 - (r*n + (1-n))^2 / (2*((b+n)+(1-a))) := by
    rw [← sub_nonneg, hgap]
    positivity
  let S := r*n + (1-n)
  have heq : 1/2 - S^2/(2*(1+n)) = factor * W1 n := by
    unfold S factor W1
    field_simp
    ring_nf
    rw [r_sq]
    ring
  have hd : 0 < (b+n)+(1-a) := by positivity
  have hs : 0 ≤ S := add_nonneg (mul_nonneg (le_trans zero_le_one r_bounds.1.le) hpos.le)
    (sub_nonneg.mpr hn.2.le)
  have hs1 : S ≤ 1+n := by unfold S; linarith [mul_le_mul_of_nonneg_right r_bounds.2.le hpos.le]
  have hh : S^2 ≤ (1+n)*((b+n)+(1-a)) := by
    rw [sq]
    exact mul_le_mul hs1 (hs1.trans (by linarith)) hs (by positivity)
  have hδ := sub_nonneg.mpr hab
  have hdif : S^2/(2*(1+n)) - S^2/(2*((b+n)+(1-a))) ≤ (b-a)/2 := by
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh hδ]
  change _ ≤ 1/2 - S^2/(2*((b+n)+(1-a))) at hle
  linarith only [hle, heq, hdif, hw]

/-- The midpoint is a minimax absolute-error estimator, with sharp radius
half the interval width. -/
theorem minimax_midpoint {a b n : ℝ} (ha : Feasible (1/2) a n)
    (hb : Feasible (1/2) b n) (hab : a ≤ b) :
    (∀ μ : Law, μ.mean ∈ Icc a b → μ.moment (1/2) = n →
      |μ.peak (1/2) - (lo a n + hi b n)/2| ≤ noisyWidth a b n/2) ∧
    (∀ v : ℝ, ∃ μ : Law, μ.mean ∈ Icc a b ∧ μ.moment (1/2) = n ∧
      noisyWidth a b n/2 ≤ |μ.peak (1/2) - v|) := by
  obtain ⟨h, l, u, hl, hu, hvl, hvu⟩ := interval_sharp ha hb hab
  constructor
  · intro μ hm hn
    obtain ⟨h1, h2⟩ := h μ hm hn
    unfold noisyWidth
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro v
  by_cases hv : v ≤ (lo a n + hi b n)/2
  · refine ⟨u, hu.1.symm ▸ (right_mem_Icc.mpr hab), hu.2, ?_⟩
    rw [hvu]
    unfold noisyWidth
    exact le_trans (by linarith) (le_abs_self _)
  · refine ⟨l, hl.1.symm ▸ (left_mem_Icc.mpr hab), hl.2, ?_⟩
    rw [hvl]
    unfold noisyWidth
    exact le_trans (by linarith) (neg_le_abs _)

end PulseThermal.Half
