import Swing.Sharp

/-! Checking later segments and auditing a sequence of putative switching
temperatures. A falling pair of on-end peaks can determine the exact
infimum in a simple data configuration. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Cycle

variable {y : ℝ}

theorem later (L : Net) (m : ℕ) :
    reading L (2*m+1) ≤ amplitude L ∧ amplitude L ≤ reading L (2*m+2) := by
  constructor
  · refine response_mono L (f:=motion (2*m+1)) (g:=wave) fun y hy =>
      mul_le_of_le_one_right (wave_pos hy).le ?_
    rw [shape,show 2*m+1+1=2*(m+1) by omega,pow_mul]
    exact sub_le_self _ (pow_nonneg (sq_nonneg _) _)
  · refine response_mono L (f:=wave) (g:=motion (2*m+2)) fun y hy =>
      le_mul_of_one_le_right (wave_pos hy).le ?_
    rw [shape,pow_succ _ (2*m+2),show 2*m+2=2*(m+1) by omega,pow_mul]
    have hp := pow_nonneg (sq_nonneg (-(y^10))) (m+1)
    have hq := pow_nonneg hy.1.le 10
    exact (le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hp (neg_nonpos.mpr hq))

theorem later_measurements {d : ℝ} (L : Net) (t : ℕ → ℝ) (base : ℝ)
    (h : ∀ k ≤ 7, |t k - (base+temperature L k)| ≤ d) :
    t 5 - t 6 - 2*d ≤ amplitude L ∧ amplitude L ≤ t 7 - t 6 + 2*d := by
  have h1 := thermometer t base h (⟨5,by decide⟩ : Fin 7)
  have h2 := thermometer t base h (⟨6,by decide⟩ : Fin 7)
  have h3 := later L 2
  norm_num at h1 h2 h3
  constructor <;> linarith only [h3.1,h3.2,(abs_le.mp h1).2,(abs_le.mp h2).1]

theorem rises (hy : y ∈ OpenUnit) :
    StrictMono (fun k : ℕ => signal y (2*k+1)) := by
  have hq : 0 < y^10 := pow_pos hy.1 _
  have hs : 0 < 1-y^10 := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by decide))
  have pair (k : ℕ) :
      signal y (2*(k+1)+1) = y^10*(y^10*signal y (2*k+1)) + (1-y^10) := by
    rw [on_step hy (k+1),show 2*(k+1)=2*k+1+1 by omega,off_step hy k,
      heating,cooling,half_power hy]
    ring
  apply strictMono_nat_of_lt_succ
  intro m
  change signal y (2*m+1) < signal y (2*(m+1)+1)
  induction m with
  | zero =>
    rw [pair,signal,signal]
    norm_num
    linarith only [mul_pos hq (mul_pos hq hs)]
  | succ m ih =>
    rw [pair (m+1),pair m]
    simpa only [pair m] using add_lt_add_right
      (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ih hq) hq) (1-y^10)

theorem temperature_rises {L : Net} (hp : 0 < amplitude L) {i j : ℕ} (hij : i < j) :
    temperature L (2*i+1) < temperature L (2*j+1) := by
  induction L with
  | nil => simp [amplitude] at hp
  | cons b L ih =>
    have h := rises b.hy hij
    rw [temperature,temperature,response_cons,response_cons]
    rcases b.hm.eq_or_lt with h0|h0
    · have hm : 0 < amplitude L := by
        simpa only [amplitude,response_cons,← h0,zero_mul,zero_add] using hp
      simpa only [← h0,zero_mul,zero_add] using ih hm
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h h0)
      (response_mono L (f:=fun y => signal y (2*i+1)) (g:=fun y => signal y (2*j+1))
        fun _ hy => (rises hy hij).le)

theorem fast (hy : y ∈ OpenUnit) (k : ℕ) :
    signal y (2*k) ∈ Icc 0 (y^10) ∧ signal y (2*k+1) ∈ Icc (1-y^10) 1 := by
  have hm := pow_nonneg hy.1.le 10
  have hh : y^10 ≤ 1 := pow_le_one₀ hy.1.le hy.2.le
  have he : signal y (2*k) ∈ Icc 0 (y^10) := by
    induction k with
    | zero => simp [signal,hm]
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,off_step hy,on_step hy,
        cooling,heating,half_power hy]
      have ht : 0 ≤ 1-(1-signal y (2*n))*y^10 :=
        sub_nonneg.mpr ((mul_le_of_le_one_left hm (sub_le_self _ ih.1)).trans hh)
      exact ⟨mul_nonneg ht hm,mul_le_of_le_one_left hm
        (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (ih.2.trans hh)) hm))⟩
  rw [on_step hy,heating,half_power hy]
  exact ⟨he,sub_le_sub_left (mul_le_of_le_one_left hm (sub_le_self _ he.1)) _,
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr (he.2.trans hh)) hm)⟩

def agrees (m : ℕ) (t : ℕ → ℝ) (r : ℝ) :=
  ∃ L : Net, 0 < amplitude L ∧ ∃ base : ℝ, ∀ k < m,
    |t (2*k)-(base+temperature L (2*k))| ≤ r ∧
    |t (2*k+1)-(base+temperature L (2*k+1))| ≤ r

theorem plateau {m : ℕ} {a b d r : ℝ} {t : ℕ → ℝ}
    (hab : a < b) (hs : ∀ k < m, |t (2*k)-a| ≤ d ∧ |t (2*k+1)-b| ≤ d)
    (hr : d < r) : agrees m t r := by
  have hm := sub_pos.mpr hab
  let y := min (1/2) ((r-d)/(b-a))
  have hy : y ∈ OpenUnit := ⟨lt_min (by norm_num) (div_pos (sub_pos.mpr hr) hm),
    lt_of_le_of_lt (min_le_left ..) (by norm_num)⟩
  have cost : (b-a)*y^10 ≤ r-d := by
    have ht : y^10 ≤ y := pow_le_of_le_one hy.1.le hy.2.le (by decide)
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp (ht.trans (min_le_right ..))
  let L := single y (b-a) hy hm.le
  refine ⟨L,?_,a,?_⟩
  · rw [amplitude,show L = single y (b-a) hy hm.le from rfl,response_single]
    exact mul_pos hm (wave_pos hy)
  intro k hk
  have h1 := abs_le.mp (hs k hk).1
  have h2 := abs_le.mp (hs k hk).2
  obtain ⟨⟨l0,u0⟩,⟨l1,u1⟩⟩ := fast hy k
  simp only [L,temperature,response_single,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals linarith only [h1.1,h1.2,h2.1,h2.2,hr,cost,mul_nonneg hm.le l0,
    mul_le_mul_of_nonneg_left u0 hm.le,mul_le_mul_of_nonneg_left l1 hm.le,
    mul_le_mul_of_nonneg_left u1 hm.le]

theorem drop_iff {m i j : ℕ} {a b d r : ℝ} {t : ℕ → ℝ}
    (hij : i < j) (hjm : j < m) (hab : a < b)
    (hs : ∀ k < m, |t (2*k)-a| ≤ d ∧ |t (2*k+1)-b| ≤ d)
    (he : t (2*i+1)-t (2*j+1)=2*d) : agrees m t r ↔ d < r := by
  refine ⟨?_,plateau hab hs⟩
  rintro ⟨L,hp,z,h⟩
  linarith only [temperature_rises hp hij,he,(abs_le.mp (h i (hij.trans hjm)).2).2,
    (abs_le.mp (h j hjm).2).1]

end PulseThermal.Swing.Cycle
