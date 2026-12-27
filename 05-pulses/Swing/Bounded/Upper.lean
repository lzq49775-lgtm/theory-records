import Swing.Bounded.Conditions

/-! A certified estimator when readout trend has a known finite budget.
The slope and each perturbation of a single thermometer reading are
bounded separately. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Bounded
open Drift (Est sumUp)

def sees (n : ℕ) (d M : ℝ) (A : Net) (t : ℕ → ℝ) :=
  ∃ c m : ℝ, |m| ≤ M ∧ ∀ k ≤ n, |t k - (c + m*(k:ℝ) + temperature A k)| ≤ d

def safe (n : ℕ) (d M L r : ℝ) (F : Est n) :=
  ∀ (A : Net), 0 < amplitude A → L ≤ amplitude A →
    ∀ t, sees n d M A t → |F (fun k => t k) - amplitude A| ≤ r * amplitude A

def solves (n : ℕ) (d M L r : ℝ) (F : Est n) :=
  safe n d M L r F ∧ ∀ s E, safe n d M L s E → r ≤ s

variable {n : ℕ} {p : ℝ[X]} {d M L r : ℝ} {z : Point}

theorem latent (hp : p.natDegree ≤ n)
    (hb : ∀ x ∈ Icc (-1:ℝ) 0, |p.eval x| ≤ 1) (A : Net) :
    (p.eval 1-1)*amplitude A ≤ ∑ i : Fin n, Drift.weight p i * reading A i ∧
    ∑ i : Fin n, Drift.weight p i * reading A i ≤ (p.eval 1+1)*amplitude A := by
  induction A with
  | nil => simp [reading,amplitude]
  | cons b A ih =>
    have hmul := mul_nonneg b.hm (wave_pos b.hy).le
    have h := abs_le.mp (hb (-(b.y^10))
      ⟨neg_le_neg (pow_le_one₀ b.hy.1.le b.hy.2.le),neg_nonpos.mpr (pow_nonneg b.hy.1.le _)⟩)
    have eq : ∑ i : Fin n, Drift.weight p i * reading (b::A) i =
        b.m*wave b.y*(p.eval 1-p.eval (-(b.y^10))) + ∑ i : Fin n, Drift.weight p i * reading A i := by
      rw [← Drift.shape_sum hp,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [reading,response_cons,motion]
      ring
    rw [eq,show amplitude (b::A) = b.m*wave b.y + amplitude A from response_cons ..]
    constructor <;> linarith only [ih.1,ih.2,mul_le_mul_of_nonneg_left h.1 hmul,
      mul_le_mul_of_nonneg_left h.2 hmul]

theorem slope (hp : p.natDegree ≤ n) :
    ∑ i : Fin n, Drift.weight p i * (-1:ℝ)^i.val = p.eval 0 - p.eval (-1) := by
  rw [Drift.expansion hp (-1)]
  simp only [pow_succ,mul_neg,mul_one,Finset.sum_neg_distrib]
  ring

theorem detrend (hp : p.natDegree ≤ n) (t : ℕ → ℝ) (m : ℝ) :
    sumUp (n:=n) p (fun k => t k) - sumUp (n:=n) p (fun k => t k - m*(k.val:ℝ)) =
      (p.eval 0 - p.eval (-1))*m := by
  unfold sumUp
  rw [← Bounded.slope hp,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ,show (i.castSucc).val = i.val from rfl,Nat.cast_add,Nat.cast_one]
  ring

def margin (n : ℕ) (z : Point) (d M : ℝ) := 2*d*(height n z - z.1) + M*(z.1-z.2)

theorem readout (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) {A : Net} {t : ℕ → ℝ}
    (h : sees n d M A t) :
    |sumUp (n:=n) (poly n z) (fun k => t k) -
      ∑ i : Fin n, Drift.weight (poly n z) i * reading A i| ≤ margin n z d M := by
  obtain ⟨c,m,hm,hc⟩ := h
  let v := fun k : ℕ => t k - m*(k:ℝ)
  have hv : ∀ k ≤ n, |v k - (c+temperature A k)| ≤ d := by
    intro k hk
    unfold v
    rw [show t k - m*(k:ℝ) - (c+temperature A k) = t k-(c+m*(k:ℝ)+temperature A k) by ring]
    exact hc k hk
  have hd : |sumUp (n:=n) (poly n z) (fun k => v k) -
      ∑ i : Fin n, Drift.weight (poly n z) i * reading A i| ≤ 2*d*(height n z-z.1) := by
    have he := Drift.weight_sum (deg n z)
    rw [poly_zero hn hz.1] at he
    rw [sumUp,← Finset.sum_sub_distrib,height,← he,mul_comm,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    have hi : 0 ≤ Drift.weight (poly n z) i := coefficients hn ho hz i
    rw [← mul_sub,abs_mul,abs_of_nonneg hi]
    exact mul_le_mul_of_nonneg_left (thermometer v c hv i) hi
  rw [margin,add_comm _ (M*(z.1-z.2))]
  refine (abs_sub_le _ (sumUp (n:=n) (poly n z) (fun k => v k)) _).trans
    (add_le_add ?_ hd)
  unfold v
  rw [detrend (deg n z),poly_zero hn hz.1,poly_end hn ho hz.1,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hz.1.2.1),mul_comm _ |m|]
  exact mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hz.1.2.1)

theorem bounds (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) {A : Net} {t : ℕ → ℝ}
    (h : sees n d M A t) :
    (height n z-1)*amplitude A - margin n z d M ≤ sumUp (n:=n) (poly n z) (fun k => t k) ∧
    sumUp (n:=n) (poly n z) (fun k => t k) ≤ (height n z+1)*amplitude A + margin n z d M := by
  have hi := abs_le.mp (Bounded.readout hn ho hz h)
  have hv := latent (deg n z) (band hn z) A
  unfold height
  constructor <;> linarith only [hi.1,hi.2,hv.1,hv.2]

def radius (n : ℕ) (z : Point) (d M L : ℝ) :=
  (L+margin n z d M)/(height n z*L+margin n z d M)

def rule (n : ℕ) (z : Point) (d M L : ℝ) : Est n :=
  fun x => L*(sumUp (poly n z) x + margin n z d M)/(height n z*L+margin n z d M)

theorem margin_nonneg (hn : 3 ≤ n) (hz : z ∈ triangle) (hd : 0 ≤ d) (hM : 0 ≤ M) :
    0 ≤ margin n z d M :=
  add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hz.2.2.trans (large hn z).le)))
    (mul_nonneg hM (sub_nonneg.mpr hz.2.1))

theorem den_pos (hn : 3 ≤ n) (hz : z ∈ triangle) (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) :
    0 < height n z*L+margin n z d M := add_pos_of_pos_of_nonneg
  (mul_pos (zero_lt_one.trans (large hn z)) hL) (margin_nonneg hn hz hd hM)

theorem upper (hn : 3 ≤ n) (ho : Odd n) (hz : regular z)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) :
    safe n d M L (radius n z d M L) (rule n z d M L) := by
  intro A _ ha t h
  have hh := bounds hn ho hz h
  have h1 := mul_le_mul_of_nonneg_left hh.1 hL.le
  have h2 := mul_le_mul_of_nonneg_left hh.2 hL.le
  have h3 := mul_le_mul_of_nonneg_left ha (margin_nonneg hn hz.1 hd hM)
  have hh' := den_pos hn hz.1 hd hM hL
  rw [rule,radius,abs_le,div_mul_eq_mul_div,← neg_div]
  constructor
  · apply le_of_mul_le_mul_right _ hh'
    rw [div_mul_cancel₀ _ hh'.ne',sub_mul,div_mul_cancel₀ _ hh'.ne']
    linarith only [h1]
  · apply le_of_mul_le_mul_right _ hh'
    rw [sub_mul,div_mul_cancel₀ _ hh'.ne',div_mul_cancel₀ _ hh'.ne']
    linarith only [h2,h3]

end PulseThermal.Swing.Cycle.Bounded
