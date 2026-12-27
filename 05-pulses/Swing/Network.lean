import PulseThermal.Model

/-! A finite unnormalised thermal spectrum. A site is the attenuation over
one clock tick T/20. The component masses have units K/W. No sum of
resistances is given to the estimator. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Swing

structure Mode where
  y : ℝ
  m : ℝ
  hy : y ∈ OpenUnit
  hm : 0 ≤ m

abbrev Net := List Mode
abbrev Obs := ℝ → ℝ

def response (L : Net) (f : Obs) : ℝ := (L.map fun b => b.m * f b.y).sum

def scale (a : ℝ) (L : Net) : Net :=
  L.map fun b => ⟨b.y,max a 0 * b.m,b.hy,mul_nonneg (le_max_right _ _) b.hm⟩

def single (y m : ℝ) (hy : y ∈ OpenUnit) (hm : 0 ≤ m) : Net := [⟨y,m,hy,hm⟩]

@[simp] theorem response_nil (f : Obs) : response [] f = 0 := by simp [response]

@[simp] theorem response_cons (b : Mode) (L : Net) (f : Obs) :
    response (b::L) f = b.m * f b.y + response L f := by simp [response]

@[simp] theorem response_append (A B : Net) (f : Obs) :
    response (A++B) f = response A f + response B f := by simp [response]

@[simp] theorem response_scale (a : ℝ) (L : Net) (f : Obs) :
    response (scale a L) f = max a 0 * response L f := by
  induction L with
  | nil => simp [scale]
  | cons b L ih =>
    change max a 0 * b.m * f b.y + response (scale a L) f = _
    rw [ih,response_cons,mul_add,mul_assoc]

@[simp] theorem response_single {y m : ℝ} (hy : y ∈ OpenUnit) (hm : 0 ≤ m) (f : Obs) :
    response (single y m hy hm) f = m * f y := by simp [single]

theorem response_nonneg (L : Net) (f : Obs) (h : ∀ x ∈ OpenUnit, 0 ≤ f x) :
    0 ≤ response L f := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [response_cons]
    exact add_nonneg (mul_nonneg b.hm (h b.y b.hy)) ih

theorem response_add (L : Net) (f g : Obs) :
    response L (fun x => f x + g x) = response L f + response L g := by
  induction L with
  | nil => simp
  | cons b L ih => rw [response_cons,ih,response_cons,response_cons]; ring

theorem response_sub (L : Net) (f g : Obs) :
    response L (fun x => f x - g x) = response L f - response L g := by
  induction L with
  | nil => simp
  | cons b L ih => rw [response_cons,ih,response_cons,response_cons]; ring

theorem response_mul (L : Net) (a : ℝ) (f : Obs) :
    response L (fun x => a * f x) = a * response L f := by
  induction L with
  | nil => simp
  | cons b L ih => rw [response_cons,ih,response_cons]; ring

theorem response_ext (L : Net) {f g : Obs} (h : ∀ x ∈ OpenUnit, f x = g x) :
    response L f = response L g := by
  induction L with
  | nil => simp
  | cons b L ih => rw [response_cons,response_cons,h b.y b.hy,ih]

theorem response_mono (L : Net) {f g : Obs} (h : ∀ x ∈ OpenUnit, f x ≤ g x) :
    response L f ≤ response L g := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [response_cons,response_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h b.y b.hy) b.hm) ih

def step (s y : ℝ) := 1 - (y^20)^s
def tick (i : ℕ) (y : ℝ) := 1 - y^i
def high (d y : ℝ) := kernel d (y^20)
def low (d y : ℝ) := cooling (y^20) (1-d) (high d y)
def wave (y : ℝ) := (1-y^10)/(1+y^10)

theorem period {y : ℝ} (hy : y ∈ OpenUnit) : y^20 ∈ OpenUnit :=
  ⟨pow_pos hy.1 _,pow_lt_one₀ hy.1.le hy.2 (by decide)⟩

theorem realization {T y : ℝ} (hT : 0 < T) (hy : y ∈ OpenUnit) :
    ∃ τ : ℝ, 0 < τ ∧ decay (T/20) τ = y ∧ decay T τ = y^20 := by
  obtain ⟨τ,hτ,e⟩ := decay_realizable (show 0 < T/20 by positivity) hy
  refine ⟨τ,hτ,e,?_⟩
  have h := decay_scale (T/20) τ (20:ℕ)
  rw [show ((20:ℕ):ℝ)*(T/20) = T by push_cast; ring,e,Real.rpow_natCast] at h
  exact h

theorem tick_eq (i : ℕ) {y : ℝ} (hy : y ∈ OpenUnit) :
    step (i/20) y = tick i y := by
  unfold step tick
  rw [← Real.rpow_natCast_mul hy.1.le,show ((20:ℕ):ℝ)*(i/20) = (i:ℝ) by
    push_cast
    ring,Real.rpow_natCast]

theorem tick_nonneg (i : ℕ) {y : ℝ} (hy : y ∈ OpenUnit) : 0 ≤ tick i y :=
  sub_nonneg.mpr (pow_le_one₀ hy.1.le hy.2.le)

theorem wave_pos {y : ℝ} (hy : y ∈ OpenUnit) : 0 < wave y :=
  div_pos (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by decide)))
    (by have := hy.1; positivity)

theorem trough {d y s : ℝ} (hd : d ∈ OpenUnit) (hy : y ∈ OpenUnit) (hs : 0 ≤ s) :
    low d y ≤ heating (y^20) s (low d y) ∧
    (s ≤ 1-d → low d y ≤ cooling (y^20) s (high d y)) := by
  have hx := period hy
  have hk : high d y ∈ UnitSeg := Ioo_subset_Icc_self (kernel_bounds hd hx)
  have hv : low d y ∈ UnitSeg :=
    ⟨mul_nonneg hk.1 (Real.rpow_nonneg hx.1.le _),
     (peak_dominates hx hd (sub_nonneg.mpr hd.2.le)).1.trans hk.2⟩
  refine ⟨?_, fun h => (segment_order hx hk h).2⟩
  simpa [heating] using (segment_order hx hv hs).1

theorem low_eq {d y : ℝ} (hy : y ∈ OpenUnit) :
    low d y = 1 - high (1-d) y := by
  have h := period hy
  have hmul : (y^20) ^ d * (y^20) ^ (1-d) = y^20 := by
    rw [← Real.rpow_add h.1,show d+(1-d)=1 by ring,Real.rpow_one]
  rw [low,cooling,high,high,kernel_formula _ h.2.ne,kernel_formula _ h.2.ne]
  field_simp [(sub_pos.mpr h.2).ne']
  linarith only [hmul]

theorem wave_eq {y : ℝ} (hy : y ∈ OpenUnit) : high (1/2) y - low (1/2) y = wave y := by
  have hp : (y^20) ^ (1/2:ℝ) = y^10 := by
    have h := tick_eq 10 hy
    rw [show ((10:ℕ):ℝ)/20=1/2 by norm_num] at h
    unfold step tick at h
    linarith only [h]
  have hz := period hy
  rw [low,cooling,show (1:ℝ)-1/2=1/2 by norm_num,high,kernel_formula _ hz.2.ne,hp,wave]
  have ht : 0 < 1 + y^10 := by have := hy.1; positivity
  field_simp [(sub_pos.mpr hz.2).ne',ht.ne']
  ring

theorem swing_physical (L : Net) :
    response L (high (1/2)) - response L (low (1/2)) = response L wave := by
  rw [← response_sub]
  exact response_ext L fun _ h => wave_eq h

end PulseThermal.Swing
