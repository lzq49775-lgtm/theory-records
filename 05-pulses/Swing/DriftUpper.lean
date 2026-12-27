import Swing.DriftModel

/-! A general upper bound for endpoint-tied extrapolation polynomials.
The individual errors are on the endpoint readings, with no independence
assumption on the differences used by the algorithm. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Drift

variable {n : ℕ} {p : ℝ[X]} {d l r w : ℝ}

theorem latent (hp : Admissible n p) (A : Net) :
    (p.eval 1-1)*amplitude A ≤ ∑ i : Fin n, weight p i * reading A i ∧
    ∑ i : Fin n, weight p i * reading A i ≤ (p.eval 1+1)*amplitude A := by
  induction A with
  | nil => simp [reading,amplitude]
  | cons b A ih =>
    have hmul := mul_nonneg b.hm (wave_pos b.hy).le
    have h := abs_le.mp (hp.band (-(b.y^10))
      ⟨neg_le_neg (pow_le_one₀ b.hy.1.le b.hy.2.le),neg_nonpos.mpr (pow_nonneg b.hy.1.le _)⟩)
    have eq : ∑ i : Fin n, weight p i * reading (b::A) i =
        b.m*wave b.y*(p.eval 1-p.eval (-(b.y^10))) + ∑ i : Fin n, weight p i * reading A i := by
      rw [← shape_sum hp.deg,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [reading,response_cons,motion]
      ring
    rw [eq,show amplitude (b::A) = b.m*wave b.y + amplitude A from response_cons ..]
    constructor <;> linarith only [ih.1,ih.2,mul_le_mul_of_nonneg_left h.1 hmul,
      mul_le_mul_of_nonneg_left h.2 hmul]

def margin (p : ℝ[X]) (d : ℝ) := 2*d*(p.eval 1 - p.eval 0)

theorem readout (hp : Admissible n p) {A : Net} {t : ℕ → ℝ} (h : sees n d A t) :
    |sumUp (n:=n) p (fun k => t k) - ∑ i : Fin n, weight p i * reading A i| ≤ margin p d := by
  obtain ⟨c,m,hc⟩ := h
  let v := fun k : ℕ => t k - m*(k:ℝ)
  have hv : ∀ k ≤ n, |v k - (c+temperature A k)| ≤ d := by
    intro k hk
    unfold v
    rw [show t k - m*(k:ℝ) - (c+temperature A k) = t k-(c+m*(k:ℝ)+temperature A k) by ring]
    exact hc k hk
  rw [← remove hp t m,sumUp,← Finset.sum_sub_distrib,margin,← weight_sum hp.deg,
    mul_comm,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ weight p i from hp.sign i)]
  exact mul_le_mul_of_nonneg_left (thermometer v c hv i) (hp.sign i)

theorem band (hp : Admissible n p) {A : Net} {t : ℕ → ℝ} (h : sees n d A t) :
    (p.eval 1-1)*amplitude A - margin p d ≤ sumUp (n:=n) p (fun k => t k) ∧
    sumUp (n:=n) p (fun k => t k) ≤ (p.eval 1+1)*amplitude A + margin p d := by
  have hi := abs_le.mp (readout hp h)
  have hv := latent hp A
  constructor <;> linarith only [hi.1,hi.2,hv.1,hv.2]

def radius (p : ℝ[X]) (d w : ℝ) :=
  (w+margin p d)/(p.eval 1*w+margin p d)

def rule (n : ℕ) (p : ℝ[X]) (d w : ℝ) : Est n :=
  fun x => w*(sumUp p x + margin p d)/(p.eval 1*w+margin p d)

theorem margin_nonneg (hp : Admissible n p) (hd : 0 ≤ d) : 0 ≤ margin p d := by
  have hb := (abs_le.mp (hp.band _ ⟨neg_nonpos.mpr zero_le_one,le_rfl⟩)).2
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (hb.trans hp.large.le))

theorem den_pos (hp : Admissible n p) (hd : 0 ≤ d) (hw : 0 < w) :
    0 < p.eval 1*w+margin p d :=
  add_pos_of_pos_of_nonneg (mul_pos (zero_lt_one.trans hp.large) hw) (margin_nonneg hp hd)

theorem upper (hp : Admissible n p) (hd : 0 ≤ d) (hw : 0 < w) (hl : w ≤ l ∨ d = 0) :
    safe n d l (radius p d w) (rule n p d w) := by
  intro A _ ha t h
  have hh := band hp h
  have h1 := mul_le_mul_of_nonneg_left hh.1 hw.le
  have h2 := mul_le_mul_of_nonneg_left hh.2 hw.le
  have h3 : margin p d * w ≤ margin p d * amplitude A := by
    rcases hl with hl|hl
    · exact mul_le_mul_of_nonneg_left (hl.trans ha) (margin_nonneg hp hd)
    · simp [hl,margin]
  have hz := den_pos hp hd hw
  rw [rule,radius,abs_le,div_mul_eq_mul_div,← neg_div]
  constructor
  · apply le_of_mul_le_mul_right _ hz
    rw [div_mul_cancel₀ _ hz.ne',sub_mul,div_mul_cancel₀ _ hz.ne']
    linarith only [h1]
  · apply le_of_mul_le_mul_right _ hz
    rw [sub_mul,div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne']
    linarith only [h2,h3]

end PulseThermal.Swing.Cycle.Drift
