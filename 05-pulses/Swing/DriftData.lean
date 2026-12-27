import Swing.DriftModel

/-! A separation certificate for a short record with unknown linear
instrument drift. Two endpoint differences and two longer differences
eliminate both nuisance parameters. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Cycle.Drift.Data

def pulse (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => u*pulse u k + (1+(-1:ℝ)^k)/2

def aa (t : ℝ) := 2*t^5 + 4*t^4 + 6*t^3 + 3*t^2
def bb (t : ℝ) := 4*t^3 + 3*t^2 + 2*t + 1
def cc (t : ℝ) := 2*t+1
def mm (t : ℝ) := 2*t^3*(t+1)^2

def score (t : ℝ) (v : ℕ → ℝ) :=
  mm t*(v 0-v 2) + aa t*(v 3-v 1) - bb t*(v 5-v 3) + cc t*(v 7-v 5)

def factor (t u : ℝ) :=
  2*t^3 + 4*t^2*u + 4*t^2 + 2*t*u^2 + 4*t*u + 2*t + u^2 + u

def fit (z m : ℝ) (f : ℕ → ℝ) (k : ℕ) := z + m*(k:ℝ) + f k

variable {t u : ℝ}

theorem signal_formula (y : ℝ) (k : ℕ) :
    signal y k = (1-y^10)*pulse (y^10) k := by
  induction k with
  | zero => simp [signal,pulse]
  | succ k ih =>
    rw [signal,ih,pulse]
    ring

theorem score_fit (t z m : ℝ) (f : ℕ → ℝ) : score t (fit z m f) = score t f := by
  unfold score fit mm aa bb cc
  push_cast
  ring

theorem score_sum (t a : ℝ) (f g : ℕ → ℝ) :
    score t (fun k => a*f k+g k) = a*score t f + score t g := by
  unfold score
  ring

theorem score_pulse (t u : ℝ) :
    score t (pulse u) = -(t-u)^2*u*(1-u)*factor t u := by
  norm_num [score,pulse,aa,bb,cc,mm,factor]
  ring

theorem sign (ht : 0 < t) (hu : u ∈ OpenUnit) :
    score t (pulse u) ≤ 0 ∧ (score t (pulse u) = 0 → u = t) := by
  have h1 := hu.1
  have h2 := sub_pos.mpr hu.2
  have hf : 0 < factor t u := by unfold factor; positivity
  rw [score_pulse]
  constructor
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) h1.le) h2.le) hf.le
  · intro h
    by_contra hne
    have hh : 0 < (t-u)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (neg_neg_of_pos hh) h1) h2) hf).ne h

theorem separates (ht : 0 < t) (A : Net) :
    score t (temperature A) ≤ 0 ∧
      (score t (temperature A) = 0 → ∀ k, temperature A k = temperature A 1 * pulse t k) := by
  induction A with
  | nil => simp [temperature,score]
  | cons b A ih =>
    let u := b.y^10
    let v := b.m*(1-u)
    have hu : u ∈ OpenUnit :=
      ⟨pow_pos b.hy.1 _,pow_lt_one₀ b.hy.1.le b.hy.2 (by decide)⟩
    have hv : 0 ≤ v := mul_nonneg b.hm (sub_nonneg.mpr hu.2.le)
    have eq : temperature (b::A) = fun k => v*pulse u k + temperature A k := by
      funext k
      rw [temperature,response_cons,signal_formula]
      unfold v u temperature
      ring
    have hs := sign ht hu
    have hh := mul_nonpos_of_nonneg_of_nonpos hv hs.1
    rw [eq,score_sum]
    refine ⟨add_nonpos hh ih.1,?_⟩
    intro he k
    have eA := ih.2 (by linarith only [ih.1,hh,he]) k
    have hB : v*score t (pulse u) = 0 := by linarith only [ih.1,hh,he]
    dsimp only
    rw [eA,show pulse u 1 = 1 by norm_num [pulse]]
    rcases mul_eq_zero.mp hB with hz|hz
    · rw [hz]; ring
    · rw [hs.2 hz]; ring

theorem saturate (ht : 0 < t) {v f : ℕ → ℝ}
    (h : score t v ≤ score t f)
    (h0 : f 0 ≤ v 0) (h1 : v 1 ≤ f 1) (h2 : v 2 ≤ f 2)
    (h3 : f 3 ≤ v 3) (h5 : v 5 ≤ f 5) (h7 : f 7 ≤ v 7) :
    score t v = score t f ∧ v 0 = f 0 ∧ v 1 = f 1 ∧ v 2 = f 2 ∧ v 3 = f 3 := by
  have hm : 0 < mm t := by unfold mm; positivity
  have ha : 0 < aa t := by unfold aa; positivity
  have hb : 0 < bb t := by unfold bb; positivity
  have hc : 0 < cc t := by unfold cc; positivity
  have hm0 := mul_le_mul_of_nonneg_left h0 hm.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hm.le
  have ha1 := mul_le_mul_of_nonneg_left h1 ha.le
  have ha3 := mul_le_mul_of_nonneg_left h3 ha.le
  have hb3 := mul_le_mul_of_nonneg_left h3 hb.le
  have hb5 := mul_le_mul_of_nonneg_left h5 hb.le
  have hc7 := mul_le_mul_of_nonneg_left h7 hc.le
  have hc5 := mul_le_mul_of_nonneg_left h5 hc.le
  unfold score at h ⊢
  refine ⟨?_,mul_left_cancel₀ hm.ne' ?_,mul_left_cancel₀ ha.ne' ?_,mul_left_cancel₀ hm.ne' ?_,
    mul_left_cancel₀ ha.ne' ?_⟩
  all_goals linarith only [h,hm0,hm2,ha1,ha3,hb3,hb5,hc7,hc5]

end PulseThermal.Swing.Cycle.Drift.Data
