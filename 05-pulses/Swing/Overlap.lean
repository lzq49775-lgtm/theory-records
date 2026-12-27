import Swing.Reference

/-! A pair of physical systems consistent with one thermometer trace.
The offsets are unknown constants, while individual samples have a
known uniform error. The construction works at every positive scale. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Swing.Cycle.Thermo

variable {n : ℕ} {h l d w : ℝ}

def sees (n : ℕ) (d : ℝ) (L : Net) (t : ℕ → ℝ) :=
  ∃ z : ℝ, ∀ k ≤ n, |t k - (z+temperature L k)| ≤ d

theorem signal_unit {y : ℝ} (hy : y ∈ OpenUnit) (k : ℕ) : signal y k ∈ Icc 0 1 := by
  have hm : y^10 ≤ 1 := pow_le_one₀ hy.1.le hy.2.le
  rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
  · rw [hj,← two_mul]
    exact ⟨(fast hy j).1.1,(fast hy j).1.2.trans hm⟩
  · rw [hj]
    exact ⟨(sub_nonneg.mpr hm).trans (fast hy j).2.1,(fast hy j).2.2⟩

theorem equal (A B : Net) (he : ∀ k < n, reading A k = reading B k) :
    ∀ k ≤ n, temperature A k = temperature B k := by
  intro k
  induction k with
  | zero =>
    intro _
    have z (L : Net) : temperature L 0 = 0 := by
      induction L with
      | nil => simp [temperature]
      | cons b L ih =>
        rw [temperature,response_cons,signal,mul_zero,zero_add]
        exact ih
    rw [z,z]
  | succ k ih =>
    intro hk
    have e := he k hk
    rw [reading_eq,reading_eq,ih (Nat.le_of_succ_le hk)] at e
    linarith only [mul_left_cancel₀ (by exact pow_ne_zero _ (by norm_num) : (-1:ℝ)^k ≠ 0) e]

theorem joint {A B : Net} (he : ∀ k < n, reading A k = reading B k)
    (hy : h ∈ OpenUnit) (hw : 0 ≤ w) (hd : w ≤ 4*d) :
    ∃ t, sees n d (A ++ single h w hy hw) t ∧ sees n d B t := by
  let t := fun k => temperature B k + w * signal h k / 2 - w/4
  have bound (k : ℕ) : 0 ≤ w * signal h k ∧ w * signal h k ≤ w :=
    ⟨mul_nonneg hw (signal_unit hy k).1,mul_le_of_le_one_right hw (signal_unit hy k).2⟩
  refine ⟨t,⟨-w/2,?_⟩,⟨0,?_⟩⟩
  · intro k hk
    have eq := equal A B he k hk
    have hr : temperature (A ++ single h w hy hw) k = temperature B k + w * signal h k := by
      rw [← eq,temperature,temperature,response_append,response_single]
    rw [hr]
    unfold t
    rw [abs_le]
    constructor <;> linarith only [hd,(bound k).1,(bound k).2]
  · intro k _
    unfold t
    rw [abs_le]
    constructor <;> linarith only [hd,(bound k).1,(bound k).2]

def spread (n : ℕ) (l w h : ℝ) :=
  2*l/(H n (outside h)-1) * ((H n (outside h)+1)/2) + w * wave h

theorem spread_zero (n : ℕ) (l w : ℝ) :
    spread n l w 0 = l * (gain n+1)/(gain n-1) + w := by
  simp only [spread,show outside 0 = 1 by norm_num [outside],gain,wave]
  norm_num
  ring

theorem spread_cont (hn : 0 < n) (l w : ℝ) :
    ContinuousAt (spread n l w) 0 := by
  have hc : ContinuousAt outside 0 := by
    unfold outside
    fun_prop (disch:=norm_num)
  have hg : ContinuousAt (fun h => H n (outside h)) 0 := (H_cont n).continuousAt.comp hc
  have h0 : H n (outside 0)-1 ≠ 0 := by
    rw [show outside 0 = 1 by norm_num [outside],← gain]
    exact (sub_pos.mpr (gain_gt hn)).ne'
  unfold spread wave
  fun_prop (disch:=first | exact h0 | norm_num)

theorem indistinguishable (hn : 0 < n) (hl : 0 < l) (hw : 0 ≤ w) (hd : w ≤ 4*d)
    (hh : h ∈ Ioo (0:ℝ) (1/2)) :
    ∃ A B t, amplitude A = spread n l w h ∧ amplitude B = l ∧ l < amplitude A ∧
      sees n d A t ∧ sees n d B t := by
  obtain ⟨A,B,hA,hB,he⟩ := pair hn hh
  have hy : h ∈ OpenUnit := ⟨hh.1,by linarith only [hh.2]⟩
  have hp := sub_pos.mpr (H_large hn (outside_one hh))
  let s := 2*l/(H n (outside h)-1)
  have hs : 0 < s := div_pos (by positivity) hp
  have eq : s * ((H n (outside h)-1)/2) = l := by
    unfold s
    field_simp
  obtain ⟨t,ht,hu⟩ := joint (A:=scale s A) (B:=scale s B)
    (fun k hk => by rw [reading_scale _ hs.le,reading_scale _ hs.le,he k hk]) hy hw hd
  refine ⟨_,_,t,?_,?_,?_,ht,hu⟩
  · rw [amplitude_add,amplitude_scale _ hs.le,hA,amplitude,response_single]
    rfl
  · rw [amplitude_scale _ hs.le,hB]
    exact eq
  · rw [amplitude_add,amplitude_scale _ hs.le,hA,amplitude,response_single]
    linarith only [hs,eq,mul_nonneg hw (wave_pos hy).le]

end PulseThermal.Swing.Cycle.Thermo
