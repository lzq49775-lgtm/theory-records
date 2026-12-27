import PulseThermal.Model

/-! A necessary condition when only cyclic temperatures are available.
For duty 3/4, four readings spaced by a quarter-period have a sum
independent of phase. No timing error or temperature drift is absorbed. -/
noncomputable section
namespace PulseThermal.Phase

structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Four.sum (v : Four) := v.a + v.b + v.c + v.d
def Four.turn (v : Four) : Four := ⟨v.b,v.c,v.d,v.a⟩
def rotate : ℕ → Four → Four
  | 0,v => v
  | k+1,v => (rotate k v).turn

theorem sum_rotate (k : ℕ) (v : Four) : (rotate k v).sum = v.sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rotate,← ih]
    unfold Four.turn Four.sum
    ring

/-- z is the decay in one quarter-period. -/
def pk (z : ℝ) := kernel (3/4) (z^4)
def trace (s z : ℝ) : Four :=
  ⟨heating z s (z*pk z),heating z (1+s) (z*pk z),
    heating z (2+s) (z*pk z),cooling z s (pk z)⟩

theorem balance {z : ℝ} (hz : z ∈ OpenUnit) :
    pk z * (1+z+z^2+z^3) = 1+z+z^2 := by
  have hx := pow_lt_one₀ hz.1.le hz.2 (by norm_num : (4:ℕ) ≠ 0)
  have he : (z^4)^((3:ℝ)/4) = z^3 := by
    rw [← Real.rpow_natCast_mul hz.1.le,
      show ((4:ℕ):ℝ)*(3/4) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hu : pk z * (1-z^4) = 1-z^3 := by
    rw [pk,kernel_formula _ hx.ne,he,div_mul_cancel₀ _ (sub_pos.mpr hx).ne']
  apply mul_right_cancel₀ (sub_pos.mpr hz.2).ne'
  linarith only [hu]

theorem sum_trace {z : ℝ} (hz : z ∈ OpenUnit) (s : ℝ) : (trace s z).sum = 3 := by
  simp only [trace,Four.sum,heating,cooling,Real.rpow_add hz.1,Real.rpow_one,Real.rpow_two]
  linarith only [congrArg (fun t => t*z^s) (balance hz)]

def quartet (μ : Law) (base gain s : ℝ) : Four :=
  ⟨base+gain*μ.avg (fun z => (trace s z).a),
   base+gain*μ.avg (fun z => (trace s z).b),
   base+gain*μ.avg (fun z => (trace s z).c),
   base+gain*μ.avg (fun z => (trace s z).d)⟩

/-- A phase is an offset s in the first quarter followed by an arbitrary
number of quarter turns. The algebra also holds for s outside [0,1]. -/
theorem phase_sum {μ : Law} (hμ : μ.Physical) (base gain s : ℝ) (k : ℕ) :
    (rotate k (quartet μ base gain s)).sum = 4*base + 3*gain := by
  have h : μ.avg (fun z => (trace s z).sum) = 3 := by
    rw [← μ.avg_const 3]
    unfold Law.avg
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun a => μ.w i * a) (sum_trace (hμ i) s)
  unfold Four.sum at h
  rw [Law.avg_add,Law.avg_add,Law.avg_add] at h
  rw [sum_rotate]
  unfold Four.sum quartet
  dsimp
  linarith only [congrArg (fun t => gain*t) h]

def close (u v : Four) (ε : ℝ) :=
  |u.a-v.a| ≤ ε ∧ |u.b-v.b| ≤ ε ∧ |u.c-v.c| ≤ ε ∧ |u.d-v.d| ≤ ε

theorem sum_close {u v : Four} {ε : ℝ} (h : close u v ε) :
    |u.sum-v.sum| ≤ 4*ε := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  rw [abs_le] at ha hb hc hd ⊢
  unfold Four.sum
  constructor <;> linarith

theorem phase_floor {μ : Law} (hμ : μ.Physical) {base gain s t ε : ℝ}
    {k l : ℕ} {u v : Four} (hu : close u (rotate k (quartet μ base gain s)) ε)
    (hv : close v (rotate l (quartet μ base gain t)) ε) :
    |u.sum-v.sum|/8 ≤ ε := by
  have h1 := sum_close hu
  have h2 := sum_close hv
  rw [phase_sum hμ,abs_le] at h1 h2
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<8),abs_le]
  constructor <;> linarith

end PulseThermal.Phase
