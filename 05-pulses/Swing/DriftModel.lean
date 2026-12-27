import Swing.Thermometry

/-! Thermometer error after an arbitrary additive affine trend in the
half-cycle index. The latent thermal law still starts from zero. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Drift

abbrev Est := Thermo.Est

def sees (n : ℕ) (d : ℝ) (A : Net) (t : ℕ → ℝ) :=
  ∃ c m : ℝ, ∀ k ≤ n, |t k - (c + m*(k:ℝ) + temperature A k)| ≤ d

def safe (n : ℕ) (d l r : ℝ) (F : Est n) :=
  ∀ (A : Net), 0 < amplitude A → l ≤ amplitude A →
    ∀ t, sees n d A t → |F (fun k => t k) - amplitude A| ≤ r * amplitude A

def solves (n : ℕ) (d l r : ℝ) (F : Est n) :=
  safe n d l r F ∧ ∀ s E, safe n d l s E → r ≤ s

variable {n : ℕ} {d l r : ℝ} {F : Est n}

theorem forget (hf : safe n d l r F) : Thermo.guard n d l r 0 F := by
  rintro A ha he t ⟨c,h⟩
  rw [add_zero]
  exact hf A ha he t ⟨c,0,by simpa only [zero_mul,add_zero] using h⟩

theorem undetectable (hn : 0 < n) (hd : 0 < d) :
    solves n d 0 1 (fun _ => 0) := by
  refine ⟨?_,fun _ _ hf => Thermo.resolution hn hd (forget hf)⟩
  intro A ha _ t _
  simp [abs_of_pos ha]

theorem one (hd : 0 ≤ d) (hl : 0 ≤ l) : solves 1 d l 1 (fun _ => 0) := by
  refine ⟨?_,?_⟩
  · intro A ha _ t _
    simp [abs_of_pos ha]
  intro s E h
  by_contra! hs
  let q := E (fun _ => 0)
  let w := l + (|q|+1)/(1-s)
  have hp := sub_pos.mpr hs
  have hh : 0 < (|q|+1)/(1-s) := div_pos (by positivity) hp
  have hw : 0 < w := add_pos_of_nonneg_of_pos hl hh
  obtain ⟨A,ha,_⟩ := atom (show (1/2:ℝ) ∈ OpenUnit by constructor <;> norm_num) hw.le
  have hv : sees 1 d A (fun _ => 0) := by
    refine ⟨-temperature A 0,temperature A 0 - temperature A 1,?_⟩
    intro k hk
    have hcase : k = 0 ∨ k = 1 := by omega
    rcases hcase with rfl|rfl <;> push_cast <;>
      ring_nf <;> simpa using hd
  have hm := (abs_le.mp (h A (by rwa [ha]) (by rw [ha]; exact le_add_of_nonneg_right hh.le)
    _ hv)).1
  rw [ha] at hm
  change -(s*w) ≤ q - w at hm
  have hu : (1-s)*w = (1-s)*l + (|q|+1) := by
    unfold w
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [hu,hm,le_abs_self q,mul_nonneg hp.le hl]

structure Admissible (n : ℕ) (p : ℝ[X]) : Prop where
  deg : p.natDegree ≤ n
  tie : p.eval (-1) = p.eval 0
  band : ∀ x ∈ Icc (-1:ℝ) 0, |p.eval x| ≤ 1
  sign : ∀ i : Fin n, 0 ≤ p.coeff (i.val+1)
  large : 1 < p.eval 1

def weight (p : ℝ[X]) (i : ℕ) := p.coeff (i+1)
def sumUp {n : ℕ} (p : ℝ[X]) (x : Fin (n+1) → ℝ) :=
  ∑ i : Fin n, weight p i * ((-1:ℝ)^i.val * (x i.succ - x i.castSucc))

variable {p : ℝ[X]}

theorem expansion (hp : p.natDegree ≤ n) (x : ℝ) :
    p.eval x = (∑ i : Fin n, weight p i*x^(i.val+1)) + p.eval 0 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun i => weight p i*x^(i+1)),pow_zero,mul_one]
  simp only [weight,coeff_zero_eq_eval_zero]

theorem weight_sum (hp : p.natDegree ≤ n) :
    ∑ i : Fin n, weight p i = p.eval 1 - p.eval 0 := by
  rw [expansion hp 1]
  simp

theorem balance (hp : Admissible n p) :
    ∑ i : Fin n, weight p i * (-1:ℝ)^i.val = 0 := by
  have h := hp.tie
  rw [expansion hp.deg (-1)] at h
  simp only [pow_succ,mul_neg,mul_one,Finset.sum_neg_distrib] at h
  linarith only [h]

theorem shape_sum (hp : p.natDegree ≤ n) (u : ℝ) :
    ∑ i : Fin n, weight p i * shape i.val u = p.eval 1 - p.eval (-u) := by
  simp only [shape,mul_sub,mul_one,Finset.sum_sub_distrib,weight_sum hp]
  rw [expansion hp (-u)]
  ring

theorem remove (hp : Admissible n p) (t : ℕ → ℝ) (m : ℝ) :
    sumUp (n:=n) p (fun k => t k - m*(k.val:ℝ)) = sumUp (n:=n) p (fun k => t k) := by
  unfold sumUp
  have h := congrArg (fun z : ℝ => z*m) (balance hp)
  simp only [Finset.sum_mul,zero_mul] at h
  symm
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,← h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ,show (i.castSucc).val = i.val from rfl,Nat.cast_add,Nat.cast_one]
  ring

end PulseThermal.Swing.Cycle.Drift
