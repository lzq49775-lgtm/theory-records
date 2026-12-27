import Profiles
import GainOptimum

/-! Realize both flow states on the same three finite positive exchangers. -/
noncomputable section
namespace Sharp
open HeatSplit Gain

variable {x r e S H : ℝ} {i j k : Tube}

/-- The nominal low fraction and the actual high fraction belong to
one exchanger. Safety holds even beyond the transfer interval. -/
structure UnitSpec (x r H : ℝ) (s : Tube) : Prop where
  inlet : s.H = H
  low : frac (stage s) (loRate x) = r
  high : frac (stage s) (hiRate x) = highFrac x r
  safe : ∀ w, loRate x ≤ w → frac (stage s) w ≤ r ∧ w*frac (stage s) w < s.V

theorem single (hx : 0 < x) (hb : x < 1) (hr : 0 < r) (hrb : r < 1) (hh : 0 < H) :
    ∃ s : Tube, UnitSpec x r H s := by
  have hl := (rate_facts hx hb).1
  have hd0 : 0 < 2-r := by linarith
  let d := (2-r)/(loRate x*r)
  have hd : 0 < d := div_pos hd0 (by positivity)
  let s : Tube := ⟨H,3/d,3/d,hh,by positivity,by positivity⟩
  have he : (stage s).d = d := by
    change 2/(3/d)+1/(3/d) = d
    field_simp; ring
  have hf : frac (stage s) (loRate x) = r := by
    unfold frac
    rw [he,div_eq_iff (by positivity)]
    unfold d
    field_simp; ring
  refine ⟨s,rfl,hf,?_,?_⟩
  · have hh' := hl.trans (rate_facts hx hb).2.1
    have hn : 0 < 1+x-x*r := by nlinarith
    unfold frac highFrac highFactor
    rw [he,div_eq_iff (by positivity)]
    unfold d loRate hiRate
    have hp := sub_pos.mpr hb
    field_simp; ring
  · intro w hw
    have hp := hl.trans_le hw
    unfold frac at hf ⊢
    rw [he] at hf ⊢
    constructor
    · rw [← hf]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by linarith only [mul_le_mul_of_nonneg_left hw hd.le])
    · change w*(2/(1+d*w)) < 3/d
      rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) hd]
      nlinarith [mul_pos hd hp]

/-- Monotonicity of one update in its inlet and its fraction. -/
theorem update_le {t T R b : ℝ} (ht : t ≤ T) (hh : T ≤ H) (hu : R < 1) (hr : R ≤ b) :
    t+R*(H-t) ≤ T+b*(H-T) := by
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu.le),
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hh)]

theorem safe_train (hl : 0 < loRate x) (hr : 0 < r) (hrb : r < 1)
    (he : 0 < e) (hs : 0 < S)
    (hi : UnitSpec x r (S/r) i) (hj : UnitSpec x (1-e) (S*(1+e)) j)
    (hk : UnitSpec x (1-e) (S*(second e+e)) k)
    (w : ℝ) (hw : loRate x ≤ w) : feasible [k,j,i] w := by
  have h1 := hi.safe w hw
  have h2 := hj.safe w hw
  have h3 := hk.safe w hw
  have hb : 1-e < 1 := by linarith
  have hp : S < j.H := by rw [hj.inlet]; nlinarith
  have hT1 : (run (train [i]) w).t ≤ S := by
    change 0 + frac (stage i) w * (i.H-0) ≤ S
    rw [zero_add,sub_zero]
    calc
      _ ≤ r*i.H := mul_le_mul_of_nonneg_right h1.1 i.hp.le
      _ = S := by rw [hi.inlet,mul_div_cancel₀ _ hr.ne']
  have hT2 : (run (train [j,i]) w).t ≤ S*second e := by
    refine (update_le hT1 hp.le (h2.1.trans_lt hb) h2.1).trans_eq ?_
    rw [hj.inlet]; unfold second; ring
  have hK : S*second e < k.H := by rw [hk.inlet]; nlinarith
  exact ⟨⟨⟨hl.trans_le hw,i.hp,h1.1.trans_lt hrb,h1.2⟩,
    hT1.trans_lt hp,h2.1.trans_lt hb,h2.2⟩,hT2.trans_lt hK,h3.1.trans_lt hb,h3.2⟩

/-- Evaluate the heat duty and the published score by the original
state machine. S is the same inlet scale at both flow rates. -/
theorem report {w b U V T : ℝ} (h : feasible [k,j,i] w)
    (hi : frac (stage i) w = r) (hj : frac (stage j) w = b)
    (hk : frac (stage k) w = b) (h1 : r*i.H = S*U)
    (h2 : S*U+b*(j.H-S*U) = S*V) (h3 : S*V+b*(k.H-S*V) = S*T) :
    heat (train [k,j,i]) w = S*(w*T) ∧
    score (train [k,j,i]) w = S*published r b U V T := by
  have hV : heat (train [k,j,i]) w = w*(run (train [k,j,i]) w).t :=
    (unit_state (physical_heating h).2).2.1
  rw [hV]
  simp only [score,train,List.map_cons,List.map_nil,run,step,hi,hj,hk,
    show (stage i).H = i.H from rfl,show (stage j).H = j.H from rfl,
    show (stage k).H = k.H from rfl,show (stage i).price = 1 from rfl,
    show (stage j).price = 1 from rfl,show (stage k).price = 1 from rfl,
    one_mul,zero_add,sub_zero,add_zero,h1,h2,h3]
  unfold published
  dsimp
  constructor <;> ring

structure TrainSpec (x r e S : ℝ) (l : List Tube) : Prop where
  length : l.length = 3
  safe : ∀ w, loRate x ≤ w → feasible l w
  atLow : heat (train l) (loRate x) = S*heatLow x e ∧
    score (train l) (loRate x) = S*scoreLow r e
  atHigh : heat (train l) (hiRate x) = S*heatHigh x r e ∧
    score (train l) (hiRate x) = S*scoreHigh x r e

theorem realize (hx : 0 < x) (hb : x < 1) (hr : 0 < r) (hrb : r < 1)
    (he : 0 < e) (heb : e < 1) (hs : 0 < S) :
    ∃ l : List Tube, TrainSpec x r e S l := by
  have hp := sub_pos.mpr heb
  have hu : 1-e < 1 := by linarith
  have ht : 0 < second e := by unfold second; positivity
  obtain ⟨i,hi⟩ := single hx hb hr hrb (show 0 < S/r by positivity)
  obtain ⟨j,hj⟩ := single hx hb hp hu (show 0 < S*(1+e) by positivity)
  obtain ⟨k,hk⟩ := single hx hb hp hu (show 0 < S*(second e+e) by positivity)
  obtain ⟨hl,hw,_⟩ := rate_facts hx hb
  have hf := safe_train hl hr hrb he hs hi hj hk
  refine ⟨[k,j,i],rfl,hf,?_,?_⟩
  · apply report (hf _ le_rfl) hi.low hj.low hk.low (S:=S) (U:=1) (V:=second e)
      (T:=outlet e)
    · rw [hi.inlet,mul_div_cancel₀ _ hr.ne',mul_one]
    · rw [hj.inlet]; unfold second; ring
    · rw [hk.inlet]; unfold outlet; ring
  · apply report (hf _ hw.le) hi.high hj.high hk.high (S:=S) (U:=highFactor x r)
      (V:=upperTwo x r e) (T:=upperThree x r e)
    · rw [hi.inlet]; unfold highFrac; field_simp; ring
    · rw [hj.inlet]; unfold upperTwo; ring
    · rw [hk.inlet]; unfold upperThree; ring

end Sharp
