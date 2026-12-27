import Swing.DriftDesign

/-! A second-difference bound of 4 h with unrestricted initial slope and offset. -/
noncomputable section
namespace PulseThermal.Swing.Cycle.Bend
open Thermo (Est radius affine total)

def second (x : ℕ → ℝ) (k : ℕ) := x (k+2) - 2*x (k+1) + x k

def sees (n : ℕ) (d h : ℝ) (A : Net) (t : ℕ → ℝ) :=
  ∃ b : ℕ → ℝ, (∀ k, k+2 ≤ n → |second b k| ≤ 4*h) ∧
    ∀ k ≤ n, |t k - temperature A k - b k| ≤ d

def safe (n : ℕ) (d h l r : ℝ) (F : Est n) :=
  ∀ A : Net, 0 < amplitude A → l ≤ amplitude A →
    ∀ t, sees n d h A t → |F (fun k => t k) - amplitude A| ≤ r * amplitude A

variable {d h l s : ℝ} {n : ℕ}

theorem embed (hd : 0 ≤ d) (hh : 0 ≤ h) {A : Net} {t : ℕ → ℝ}
    (ht : Thermo.sees n (d+h) A t) : sees n d h A t := by
  obtain ⟨c,hc⟩ := ht
  let e := fun k => max (-h) (min h (t k-(c+temperature A k)))
  have he (k) : -h ≤ e k ∧ e k ≤ h :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left ..)⟩
  refine ⟨fun k => c + e k,?_,?_⟩
  · intro k _
    dsimp only [second]
    rw [abs_le]
    constructor <;> linarith only [he k,he (k+1),he (k+2)]
  · intro k hk
    have hk' := abs_le.mp (hc k hk)
    dsimp [e]
    rw [abs_le]
    simp only [max_def,min_def]
    split_ifs <;> constructor <;> linarith

theorem lower (hn : 0 < n) (hd : 0 ≤ d) (hh : 0 ≤ h) (hl : 0 < l)
    {F : Est n} (hf : safe n d h l s F) : radius n (d+h) l ≤ s := by
  apply (Thermo.optimal hn (add_nonneg hd hh) hl.le (by linarith)).2 s F
  intro A ha he t ht
  simpa only [add_zero] using hf A ha he t (embed hd hh ht)

def stat (x : ℕ → ℝ) := -72*second x 0 + 768*second x 1 -
  2816*second x 2 + 4096*second x 3 - 2048*second x 4

set_option maxHeartbeats 3000000 in
theorem identity (x : ℕ → ℝ) : total (n:=6) (fun i => x i) = stat x := by
  norm_num [total,raw,Fin.sum_univ_succ,weight,P,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul,Polynomial.coeff_one,Polynomial.coeff_X,stat,second,
    Fin.val_succ,Fin.val_zero]
  ring

theorem contrast {A : Net} {t : ℕ → ℝ} (ht : sees 6 d h A t) :
    |stat t - stat (temperature A)| ≤ 39200*(d+h) := by
  obtain ⟨b,hb,he⟩ := ht
  have u (k : ℕ) (hk : k+2 ≤ 6) :
      |second t k - second (temperature A) k| ≤ 4*(d+h) := by
    have v := abs_le.mp (hb k hk)
    unfold second at v ⊢
    rw [abs_le]
    constructor <;> linarith only [v, abs_le.mp (he k (by omega)),
      abs_le.mp (he (k+1) (by omega)), abs_le.mp (he (k+2) hk)]
  unfold stat
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (u 0 (by decide)),abs_le.mp (u 1 (by decide)),
    abs_le.mp (u 2 (by decide)),abs_le.mp (u 3 (by decide)),abs_le.mp (u 4 (by decide))]

theorem six (hd : 0 ≤ d) (hh : 0 ≤ h) (hl : 0 < l) :
    safe 6 d h l (radius 6 (d+h) l) (affine 6 (d+h) (radius 6 (d+h) l) 0) ∧
    ∀ s F, safe 6 d h l s F → radius 6 (d+h) l ≤ s := by
  refine ⟨?_,fun _ _ hf => lower (by decide) hd hh hl hf⟩
  intro A ha he t ht
  let z := (stat t - stat (temperature A))/39200
  have hz : |z| ≤ d+h := by
    dsimp [z]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 39200),
      div_le_iff₀ (by norm_num : (0:ℝ) < 39200)]
    linarith only [contrast ht]
  let w := fun k : ℕ => temperature A k - (-1:ℝ)^k*z
  have hw : Thermo.sees 6 (d+h) A w := by
    refine ⟨0,fun k _ => ?_⟩
    simpa [w,abs_mul] using hz
  have eq : stat w = stat t := by
    norm_num [stat,second,w,z]
    ring
  have hp := (Thermo.optimal (by decide : 0 < 6) (add_nonneg hd hh)
    hl.le (by linarith)).1 A ha he w hw
  rw [affine,identity,eq,add_zero] at hp
  rw [affine,identity]
  exact hp

theorem six_limit (g : ℝ) (hg : 0 ≤ g) :
    (∃ F, safe 6 0.1 (g/4) 20 0.01 F) ↔ g ≤ 4 * (20*(0.01*19601-1)/(2*0.99*19600)-0.1) := by
  have hd : (0:ℝ) ≤ 0.1 := by norm_num
  have hh : 0 ≤ g/4 := by positivity
  have hl : (0:ℝ) < 20 := by norm_num
  have eq : radius 6 (0.1+g/4) 20 ≤ 0.01 ↔
      g ≤ 4 * (20*(0.01*19601-1)/(2*0.99*19600)-0.1) := by
    have hc : gain 6 = 19601 := by norm_num [gain,H_step,H_one,H_zero]
    rw [radius,hc,div_le_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith
  refine ⟨?_,fun h => ⟨affine 6 (0.1+g/4) (radius 6 (0.1+g/4) 20) 0,?_⟩⟩
  · rintro ⟨F,hf⟩
    exact eq.mp ((six hd hh hl).2 _ F hf)
  · intro A ha he t ht
    exact ((six hd hh hl).1 A ha he t ht).trans (mul_le_mul_of_nonneg_right (eq.mpr h) ha.le)


theorem no_finite (n : ℕ) (hn : 0 < n) (g : ℝ) (hg : 2/495 ≤ g) :
    ¬ ∃ F, safe n 0.1 (g/4) 20 0.01 F := by
  rintro ⟨F,hf⟩
  have hr := lower hn (by norm_num) (by linarith) (by norm_num) hf
  have hc := gain_gt hn
  have hp : 0 ≤ (g-2/495)*(gain n-1) :=
    mul_nonneg (by linarith) (by linarith)
  rw [radius,div_le_iff₀ (by nlinarith only [hp,hc])] at hr
  nlinarith only [hr,hp]

theorem shorter (n : ℕ) (hn : 0 < n) (hn' : n < 6) (g : ℝ) (hg : 0 ≤ g) :
    ¬ ∃ F, safe n 0.1 (g/4) 20 0.01 F := by
  rintro ⟨F,hf⟩
  have hr := lower hn (by norm_num) (by linarith) (by norm_num) hf
  have hc := gain_gt hn
  have hp : 0 ≤ g*(gain n-1) := mul_nonneg hg (by linarith)
  rw [radius,div_le_iff₀ (by nlinarith only [hp,hc])] at hr
  interval_cases n <;> norm_num [gain,H_step,H_one,H_zero] at hr <;> linarith

#print axioms no_finite
#print axioms shorter

#print axioms embed
#print axioms lower
#print axioms identity
#print axioms contrast
#print axioms six
#print axioms six_limit

end PulseThermal.Swing.Cycle.Bend
