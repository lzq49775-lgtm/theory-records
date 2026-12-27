import Swing.DriftDesign

/-! The compact design domain for a calibrated upper bound on the
absolute linear drift per half-cycle. Its two coordinates are the
endpoint values of the residual polynomial. -/
noncomputable section
open Set Polynomial Polynomial.Chebyshev
open scoped Real
namespace PulseThermal.Swing.Cycle.Bounded

abbrev Point := ℝ × ℝ
def triangle : Set Point := {z | -1 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ 1}
def regular (z : Point) := z ∈ triangle ∧ -1 < z.1 ∧ z.2 < 1
def phase (n : ℕ) (x : ℝ) := Real.arccos x / n
def arg (n : ℕ) (x : ℝ) := Real.cos (phase n x)
def span (n : ℕ) (z : Point) := arg n z.1 + arg n (-z.2)
def poly (n : ℕ) (z : Point) : ℝ[X] :=
  (P n).comp (C ((arg n z.1-1)/2) + C (span n z/2)*X)
def height (n : ℕ) (z : Point) := (poly n z).eval 1

variable {n : ℕ} {x : ℝ} {z : Point}

theorem compact : IsCompact triangle := by
  have he : triangle = (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ∩ {z : Point | z.2 ≤ z.1} := by
    ext z
    exact ⟨fun h => ⟨⟨⟨h.1.trans h.2.1,h.2.2⟩,⟨h.1,h.2.1.trans h.2.2⟩⟩,h.2.1⟩,
      fun h => ⟨h.1.2.1,h.2,h.1.1.2⟩⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd continuous_fst)

theorem phase_range (_hn : 3 ≤ n) (x : ℝ) : phase n x ∈ Icc 0 (Drift.gap n) :=
  ⟨div_nonneg (Real.arccos_nonneg x) (by positivity),
    div_le_div_of_nonneg_right (Real.arccos_le_pi x) (by positivity)⟩

theorem arg_low (hn : 3 ≤ n) (x : ℝ) : 1/2 ≤ arg n x :=
  Drift.half_cos hn (phase_range hn x)

theorem span_low (hn : 3 ≤ n) (z : Point) : 1 ≤ span n z := by
  rw [span]
  linarith only [arg_low hn z.1,arg_low hn (-z.2)]

theorem span_pos (hn : 3 ≤ n) (z : Point) : 0 < span n z :=
  zero_lt_one.trans_le (span_low hn z)

theorem coord (hn : 3 ≤ n) (hx : -1 < x) : Real.cos (Drift.gap n) < arg n x := by
  have hp : Drift.gap n ≤ π := by linarith only [Drift.gap_le hn,Real.pi_pos]
  have ha := phase_range hn x
  exact Real.strictAntiOn_cos ⟨ha.1,ha.2.trans hp⟩ ⟨(Drift.gap_pos hn).le,hp⟩
    (div_lt_div_of_pos_right (lt_of_le_of_ne (Real.arccos_le_pi x) (mt Real.arccos_eq_pi.mp (not_le.mpr hx))) (by positivity))

theorem deg (n : ℕ) (z : Point) : (poly n z).natDegree ≤ n := by
  rw [poly,natDegree_comp]
  have h : (C ((arg n z.1-1)/2) + C (span n z/2)*X).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · rw [natDegree_C]; decide
    · apply natDegree_mul_le.trans
      rw [natDegree_C,natDegree_X,zero_add]
  exact (Nat.mul_le_mul_left _ h).trans (by simpa using p_degree n)

theorem value (n : ℕ) (z : Point) (u : ℝ) :
    (poly n z).eval u = H n ((arg n z.1-1)/2 + span n z/2*u) := by
  simp [poly,eval_comp,H]

theorem value_T (n : ℕ) (z : Point) (u : ℝ) :
    (poly n z).eval u = (T ℝ (n:ℤ)).eval (arg n z.1 + span n z*u) := by
  rw [value,H_eq]
  congr 1
  ring

theorem poly_zero (hn : 3 ≤ n) (hz : z ∈ triangle) : (poly n z).eval 0 = z.1 := by
  rw [value_T,mul_zero,add_zero,arg,T_real_cos,phase]
  push_cast
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact Real.cos_arccos (hz.1.trans hz.2.1) hz.2.2

theorem poly_end (hn : 3 ≤ n) (ho : Odd n) (hz : z ∈ triangle) :
    (poly n z).eval (-1) = z.2 := by
  have he : arg n z.1 + span n z*(-1) = Real.cos (π-phase n (-z.2)) := by
    rw [Real.cos_pi_sub,span,arg,arg]
    ring
  rw [value_T,he,T_real_cos]
  push_cast
  rw [mul_sub,phase,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.cos_nat_mul_pi_sub,
    ho.neg_one_pow,Real.cos_arccos (by linarith only [hz.2.1,hz.2.2]) (by linarith only [hz.1])]
  ring

theorem band (hn : 3 ≤ n) (z : Point) (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 0) :
    |(poly n z).eval u| ≤ 1 := by
  have hp := (span_pos hn z).le
  have h1 : -1 ≤ arg n z.1 + span n z*u := by
    have h := mul_le_mul_of_nonneg_left hu.1 hp
    unfold span arg at *
    linarith only [h,Real.cos_le_one (phase n (-z.2))]
  have h2 : arg n z.1 + span n z*u ≤ 1 :=
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp hu.2)).trans (Real.cos_le_one _)
  rw [value_T,← Real.cos_arccos h1 h2,T_real_cos]
  exact Real.abs_cos_le_one _

theorem large (hn : 3 ≤ n) (z : Point) : 1 < height n z := by
  rw [height,value]
  have h : 0 < (arg n z.1-1)/2 + span n z/2*1 := by
    linarith only [arg_low hn z.1,span_low hn z]
  have he : H n 0 = 1 := by simp [H,← coeff_zero_eq_eval_zero,p_zero]
  exact he.ge.trans_lt (Drift.increasing le_rfl h (show 0 < n by omega))

theorem continuous_height (n : ℕ) : Continuous (height n) := by
  have h : height n = fun z => H n ((arg n z.1-1)/2 + span n z/2*1) :=
    funext (fun z => value n z 1)
  rw [h]
  apply (H_cont n).comp
  unfold span arg phase
  fun_prop

end PulseThermal.Swing.Cycle.Bounded
