import Swing.Overlap

/-! The lower boundary for any affine-in-swing error guarantee from noisy
temperature readings. The estimator sees the baseline sample but does not
know the true offset. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Swing.Cycle.Thermo

abbrev Est (n : ℕ) := (Fin (n+1) → ℝ) → ℝ

def guard (n : ℕ) (d l a b : ℝ) (F : Est n) :=
  ∀ (L : Net), 0 < amplitude L → l ≤ amplitude L →
    ∀ t, sees n d L t → |F (fun k => t k) - amplitude L| ≤ a * amplitude L + b

def limitLine (n : ℕ) (d a w : ℝ) :=
  (1-a*gain n)*w + 2*d*(1-a)*(gain n-1)

variable {n : ℕ} {d l a b w : ℝ} {F : Est n}

theorem necessity_at (hn : 0 < n) (hd : 0 ≤ d) (hw : 0 < w) (hl : l ≤ w)
    (hf : guard n d l a b F) : limitLine n d a w ≤ b*(gain n-1) := by
  have h : ∀ᶠ x in 𝓝[>] (0:ℝ), (1-a) * spread n w (4*d) x ≤ (1+a)*w + 2*b := by
    have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) (1/2) :=
      Filter.Eventually.and self_mem_nhdsWithin
        ((eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds)
    apply hh.mono
    intro x hx
    obtain ⟨A,B,t,ha,hb,hgt,hu,hv⟩ := indistinguishable hn hw (by linarith : 0 ≤ 4*d) le_rfl hx
    have hA := (abs_le.mp (hf A (hw.trans hgt) (hl.trans hgt.le) t hu)).1
    have hB := (abs_le.mp (hf B (by rwa [hb]) (by rwa [hb]) t hv)).2
    rw [ha] at hA
    rw [hb] at hB
    linarith only [hA,hB]
  have hc : ContinuousAt (fun x => (1-a) * spread n w (4*d) x) 0 :=
    continuousAt_const.mul (spread_cont hn w (4*d))
  have he := le_of_tendsto (hc.continuousWithinAt (s:=Ioi (0:ℝ))) h
  simp only [spread_zero] at he
  have hp := sub_pos.mpr (gain_gt hn)
  replace he := mul_le_mul_of_nonneg_right he hp.le
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ hp.ne'] at he
  rw [limitLine]
  linarith only [he]

theorem slope (hn : 0 < n) (hd : 0 ≤ d) (hl : 0 ≤ l) (hf : guard n d l a b F) :
    1 ≤ a*gain n := by
  by_contra! hc
  have hp := sub_pos.mpr hc
  let R := b*(gain n-1) - limitLine n d a l
  let x := (|R|+1)/(1-a*gain n)
  have hx : 0 < x := div_pos (by positivity) hp
  have hu := necessity_at hn hd (add_pos_of_nonneg_of_pos hl hx) (le_add_of_nonneg_right hx.le) hf
  have hz : (1-a*gain n)*x = |R|+1 := mul_div_cancel₀ _ hp.ne'
  have hh := le_abs_self R
  unfold R limitLine at hh
  unfold limitLine at hu
  unfold R limitLine at hz
  linarith only [hh,hz,hu]

theorem intercept (hn : 0 < n) (hd : 0 ≤ d) (hl : 0 ≤ l) (hf : guard n d l a b F) :
    limitLine n d a l ≤ b*(gain n-1) := by
  have hc : ContinuousAt (limitLine n d a) l := by unfold limitLine; fun_prop
  have h : ∀ᶠ w in 𝓝[>] l, limitLine n d a w ≤ b*(gain n-1) := by
    apply Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[>] l, w ∈ Ioi l)
    intro w hw
    exact necessity_at hn hd (hl.trans_lt hw) (le_of_lt hw) hf
  exact le_of_tendsto (hc.continuousWithinAt (s:=Ioi l)) h

def total {n : ℕ} (x : Fin (n+1) → ℝ) :=
  raw (fun i : Fin n => (-1:ℝ)^i.val * (x i.succ - x i.castSucc))

theorem band (hn : 0 < n) {L : Net} {t : ℕ → ℝ} (h : sees n d L t) :
    (gain n-1)*amplitude L - 2*d*(gain n-1) ≤ total (n:=n) (fun k => t k) ∧
    total (n:=n) (fun k => t k) ≤ (gain n+1)*amplitude L + 2*d*(gain n-1) := by
  obtain ⟨z,hz⟩ := h
  have hr := thermometer_bound hn L t z hz
  rw [estimate,add_zero] at hr
  change |total (n:=n) (fun k => t k)/gain n - amplitude L| ≤ _ at hr
  have h0 : 0 < gain n := zero_lt_one.trans (gain_gt hn)
  rw [abs_le] at hr
  obtain ⟨h1,h2⟩ := hr
  replace h1 := mul_le_mul_of_nonneg_right h1 h0.le
  replace h2 := mul_le_mul_of_nonneg_right h2 h0.le
  rw [neg_mul,div_mul_cancel₀ _ h0.ne',sub_mul,div_mul_cancel₀ _ h0.ne'] at h1
  rw [sub_mul,div_mul_cancel₀ _ h0.ne',div_mul_cancel₀ _ h0.ne'] at h2
  constructor <;> linarith only [h1,h2]

def affine (n : ℕ) (d a b : ℝ) : Est n :=
  fun x => (1-a)*total x/(gain n-1) + 2*d*(1-a) - b

theorem achievability (hn : 0 < n) (ha : a ≤ 1) (hc : 1 ≤ a*gain n)
    (hb : limitLine n d a l ≤ b*(gain n-1)) : guard n d l a b (affine n d a b) := by
  intro L _ hl t h
  obtain ⟨h1,h2⟩ := band hn h
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha)
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha)
  have h5 := mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr hc)
  have hp := sub_pos.mpr (gain_gt hn)
  rw [affine,abs_le]
  rw [limitLine] at hb
  constructor
  · rw [le_sub_iff_add_le,le_sub_iff_add_le,← sub_le_iff_le_add,le_div_iff₀ hp]
    linarith only [h3]
  · rw [sub_le_iff_le_add,sub_le_iff_le_add,← le_sub_iff_add_le,div_le_iff₀ hp]
    linarith only [h4,h5,hb]

theorem frontier (hn : 0 < n) (hd : 0 ≤ d) (hl : 0 ≤ l) (ha : a ≤ 1) :
    (∃ F, guard n d l a b F) ↔ 1 ≤ a*gain n ∧ limitLine n d a l ≤ b*(gain n-1) := by
  constructor
  · rintro ⟨F,hf⟩
    exact ⟨slope hn hd hl hf,intercept hn hd hl hf⟩
  · rintro ⟨hc,hb⟩
    exact ⟨_,achievability hn ha hc hb⟩

end PulseThermal.Swing.Cycle.Thermo
