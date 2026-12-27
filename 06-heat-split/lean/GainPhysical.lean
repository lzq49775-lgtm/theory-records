import GainReceiver
import GainJoint

noncomputable section
namespace Gain
open HeatSplit Bridge

def heat (l : List Stage) (x : ℝ) := (run l x).V
def marginal (l : List Stage) (x : ℝ) := (run l x).C/2
def score (l : List Stage) (x : ℝ) := (run l x).P/2
def sec (c : ℝ) (l : List Stage) (x y : ℝ) := (heat l y - heat l x)/((y-x)*c)
def costLo (c : ℝ) (l : List Stage) (x y : ℝ) := heat l x/((y-x)*c)
def costHi (c : ℝ) (l : List Stage) (x y : ℝ) := heat l y/((y-x)*c)

variable {x y c n : ℝ} {l : List Stage}

theorem temp_pos (h : Heating l x) (hne : 0 < l.length) : 0 < (run l x).t := by
  cases l with
  | nil => simp at hne
  | cons s l =>
    obtain ⟨hl,ht,hr,_⟩ := h
    exact add_pos_of_nonneg_of_pos (unit_state hl).2.2 (mul_pos hr (sub_pos.mpr ht))

theorem heat_pos (hx : 0 < x) (h : Heating l x) (hne : 0 < l.length) : 0 < heat l x :=
  by rw [heat,(unit_state h).2.1]; exact mul_pos hx (temp_pos h hne)

theorem d_pos (hx : 0 < x) (h : Heating l x) : ∀ s ∈ l, 0 < s.d := by
  induction l with
  | nil => simp
  | cons s l ih =>
    obtain ⟨hl,_,hr,hb,_⟩ := h
    refine List.forall_mem_cons.mpr ⟨?_,ih hl⟩
    unfold frac at hr hb
    have hp : 0 < 1+s.d*x := by
      by_contra! hbad
      exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos (by norm_num) hbad)) hr
    have hv := (div_lt_iff₀ hp).mp hb
    exact pos_of_mul_pos_left (by linarith : 0 < s.d*x) hx.le

theorem heat_deriv (hx : 0 < x) (h : Heating l x) :
    HasDerivAt (heat l) (marginal l x) x := (branch_deriv l hx (d_pos hx h)).2

theorem score_comparison (h : Heating l x) (hl : 0 < l.length) (hn : 2 ≤ n)
    (hk : (l.length : ℝ) ≤ n) :
    0 < marginal l x ∧ marginal l x ≤ score l x ∧ 2*score l x ≤ n*marginal l x := by
  have hp := positive_score h hl
  unfold marginal score
  by_cases h2 : 2 ≤ l.length
  · obtain ⟨ha,hb,_⟩ := run_bounds h h2
    exact ⟨by linarith, by linarith, by linarith only [hb,mul_le_mul_of_nonneg_right hk hp.le]⟩
  · have he : (run l x).P = (run l x).C := by
      match l with
      | [] => rfl
      | [_] => rfl
      | _::_::_ => simp at h2
    rw [he]
    exact ⟨by linarith,le_rfl,by nlinarith⟩

theorem sec_eq (hc : 0 < c) (hx : 0 < x) (hxy : x < y)
    (hl : Heating l x) (hh : Heating l y) :
    sec c l x y = ((run l x).t-(obs (x/y) (run l x) (run l y)).E)/c := by
  have hy := hx.trans hxy
  have hd := sub_pos.mpr hxy
  have he := sub_pos.mpr ((div_lt_one hy).mpr hxy)
  unfold sec heat
  rw [(unit_state hl).2.1,(unit_state hh).2.1]
  dsimp [obs]
  rw [show 1-x/y = (y-x)/y by field_simp]
  field_simp; ring

theorem sec_between (hc : 0 < c) (hx : 0 < x) (hxy : x < y)
    (hl : Heating l x) (hh : Heating l y) :
    marginal l y/c ≤ sec c l x y ∧ sec c l x y ≤ marginal l x/c := by
  have hy := hx.trans hxy
  have hu := decompose hxy hy hl hh
  obtain ⟨ha,hb,_⟩ := support (div_pos hx hy) ((div_lt_one hy).mpr hxy) hu 0
  rw [sec_eq hc hx hxy hl hh]
  dsimp [obs] at ha hb
  unfold marginal
  exact ⟨div_le_div_of_nonneg_right (by dsimp [obs]; linarith) hc.le,
    div_le_div_of_nonneg_right (by dsimp [obs]; linarith) hc.le⟩

/-- (7) and (9), for an increasing branch of the original simulation. -/
theorem receiver_physical (hc : 0 < c) (hx : 0 < x) (hxy : x < y)
    (hl : Heating l x) (hh : Heating l y) (hne : 0 < l.length) (hs : score l x = c) :
    (sec c l x y)^2 ≤ 4*sigma*costLo c l x y ∧
    (sec c l x y)^3 ≤ 8*(marginal l y/c)*costLo c l x y := by
  have hy := hx.trans hxy
  have hd := sub_pos.mpr hxy
  have hu := decompose hxy hy hl hh
  obtain ⟨ha,hb⟩ := receiver (div_pos hx hy) ((div_lt_one hy).mpr hxy) hu (temp_pos hl hne)
  have he : rise (x/y) = (y-x)/x := by unfold rise; field_simp
  rw [he] at ha hb
  change (run l x).P/2 = c at hs
  dsimp [obs] at ha hb
  rw [hs] at ha hb
  rw [sec_eq hc hx hxy hl hh]
  unfold costLo heat marginal
  rw [(unit_state hl).2.1]
  dsimp [obs]
  rw [div_mul_eq_mul_div,div_le_iff₀ hx] at ha hb
  rw [sub_sub_cancel] at hb
  constructor
  · rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ha hc.le]
  · rw [div_pow,← mul_div_assoc 8,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg c)]

/-- (5) and the stronger (10), with no aggregate marginal assumption. -/
theorem donor_physical (hc : 0 < c) (hx : 0 < x) (hxy : x < y)
    (hl : Heating l x) (hh : Heating l y) (hk : (l.length:ℝ) ≤ n) (hs : score l y = c) :
    9 ≤ 2*n*costHi c l x y ∧
    marginal l x/c ≤ (kappa*n+1)*(costHi c l x y)^2 := by
  have hy := hx.trans hxy
  have hd := sub_pos.mpr hxy
  have ht := div_pos hx hy
  have hb := (div_lt_one hy).mpr hxy
  have hu := decompose hxy hy hl hh
  have hT : 0 ≤ temp (x/y) (obs (x/y) (run l x) (run l y)) := by
    rw [obs_temp hb]; exact (unit_state hh).2.2
  have ha := donor_base ht hb hu hk hT
  have h1 := donor_joint ht hb hu hk hT
  have he : 1-x/y = (y-x)/y := by field_simp
  rw [obs_temp hb,he] at ha h1
  change (run l y).P/2 = c at hs
  dsimp [obs] at ha h1
  rw [hs] at ha h1
  rw [sub_sub_cancel] at h1
  unfold costHi heat marginal
  rw [(unit_state hh).2.1]
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hy] at ha
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h1
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [ha]
  · rw [div_pow,← mul_div_assoc,div_le_div_iff₀ hc (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h1 hc.le]

end Gain
