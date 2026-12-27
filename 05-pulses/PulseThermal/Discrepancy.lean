import PulseThermal.TickPanels

/-! A general lower bound from a dual test and an upper bound from a finite
physical spectrum. The observations are thermal impedances, not normalized
fractions. Each branch carries its own positive resistance. -/
noncomputable section
namespace PulseThermal.Joint

abbrev Network := List (ℝ × ℝ)
def physical (s : Network) := s ≠ [] ∧ ∀ y ∈ s, y.1 ∈ OpenUnit ∧ 0 < y.2

def predict (o : Obs) : Network → ℝ
  | [] => 0
  | y::s => y.2 * o.response y.1 + predict o s

def fits (rows : List Obs) (s : Network) (ε : ℝ) :=
  ∀ o ∈ rows, |predict o s - q o.value| ≤ ε

def possible (rows : List Obs) : Set ℝ :=
  {ε | ∃ s : Network, physical s ∧ fits rows s ε}
def discrepancy (rows : List Obs) := sInf (possible rows)

def mass (s : List Term) := tally (fun _ => 1) s
def data (s : List Term) := tally Obs.value s
def uses (rows : List Obs) (s : List Term) := ∀ c ∈ s, c.obs ∈ rows
def force (rows : List Obs) (pos neg : List Term) (L : ℕ) :=
  uses rows pos ∧ uses rows neg ∧ 0 < mass pos + mass neg ∧
    data neg + (mass pos + mass neg)*L ≤ data pos

instance (s : List Term) : Decidable (regularTerms s) := by
  unfold regularTerms
  infer_instance
instance (rows : List Obs) (pos neg : List Term) (L : ℕ) :
    Decidable (force rows pos neg L) := by
  unfold force uses
  infer_instance

theorem total_scale (s : List Term) (a : ℝ) (f : Obs → ℝ) :
    total (fun o => a*f o) s = a*total f s := by
  induction s with
  | nil => simp [total]
  | cons c s ih => rw [total,ih,total]; ring

theorem total_const (s : List Term) (a : ℝ) :
    total (fun _ => a) s = (mass s:ℝ)*a := by
  unfold mass
  induction s with
  | nil => simp [total,tally]
  | cons c s ih =>
    change _ + _ = ((c.mult * 1 + tally (fun _ => 1) s : ℕ):ℝ)*a
    rw [ih]
    push_cast
    ring

variable {rows : List Obs} {pos neg : List Term} {s : Network} {ε : ℝ} {L U : ℕ}

theorem sum_dominance (h : covered pos neg 0 W)
    (hs : ∀ y ∈ s, y.1 ∈ OpenUnit ∧ 0 < y.2) :
    total (fun o => predict o s) pos ≤ total (fun o => predict o s) neg := by
  induction s with
  | nil => simp only [predict,total_const,mul_zero,le_refl]
  | cons y s ih =>
    have hy := hs y (List.mem_cons_self ..)
    have ht := continuum h (x:=y.1) ⟨hy.1.1.le,hy.1.2.le⟩
    simp only [predict,total_add,total_scale]
    exact add_le_add (mul_le_mul_of_nonneg_left ht hy.2.le)
      (ih fun z hz => hs z (List.mem_cons_of_mem _ hz))

theorem dual (h : covered pos neg 0 W) (hg : force rows pos neg L)
    (hε : ε ∈ possible rows) : q L ≤ ε := by
  obtain ⟨s,hs,hf⟩ := hε
  obtain ⟨hp,hn,hd,he⟩ := hg
  have h1 := total_mono (s:=pos) (f:=fun o => q o.value) (g:=fun o => predict o s + ε)
    (fun c hc => by
      have hy := hf c.obs (hp c hc)
      rw [abs_sub_comm] at hy
      exact sub_le_iff_le_add'.mp (abs_le.mp hy).2)
  have h2 := total_mono (s:=neg) (f:=fun o => predict o s) (g:=fun o => q o.value + ε)
    (fun c hc => sub_le_iff_le_add'.mp (abs_le.mp (hf c.obs (hn c hc))).2)
  rw [total_add,total_const] at h1 h2
  have e := qmono.mpr he
  rw [qadd,qmul,Nat.cast_add,data,data,tally_eval,tally_eval] at e
  have hmass : 0 < (mass pos:ℝ) + mass neg := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ hmass
  linarith only [e,h1,h2,sum_dominance h hs.2]

structure Mode where
  x : ℕ
  w : ℕ
deriving DecidableEq

def charges (f : ℕ → ℕ) : List Mode → ℕ
  | [] => 0
  | y::s => Nat.add (Nat.mul y.w (f y.x)) (charges f s)
def model (ms : List Mode) : Network := ms.map (fun y => (q y.x,q y.w))
def active (ms : List Mode) :=
  ms ≠ [] ∧ ∀ y ∈ ms, 0 < y.x ∧ y.x < W ∧ 0 < y.w
def test (ms : List Mode) (U : ℕ) (o : Obs) :=
  o.valid ∧ W*o.value ≤ charges o.bottom ms + W*U ∧
  charges o.top ms ≤ W*o.value + W*U
def exhibit (rows : List Obs) (ms : List Mode) (U : ℕ) :=
  active ms ∧ ∀ o ∈ rows, test ms U o

instance (rows : List Obs) (ms : List Mode) (U : ℕ) : Decidable (exhibit rows ms U) := by
  unfold exhibit active test
  infer_instance

variable {ms : List Mode}

theorem active_model (hm : active ms) : physical (model ms) := by
  constructor
  · simpa [model] using hm.1
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  obtain ⟨a,b,c⟩ := hm.2 y hy
  exact ⟨⟨qpos a,(qstrict.mpr b).trans_eq qW⟩,qpos c⟩

theorem charge_bounds {o : Obs} (ho : o.valid)
    (hm : ∀ y ∈ ms, 0 < y.x ∧ y.x < W ∧ 0 < y.w) :
    q (charges o.bottom ms) ≤ W*predict o (model ms) ∧
      W*predict o (model ms) ≤ q (charges o.top ms) := by
  induction ms with
  | nil => simp [charges,model,predict,qzero]
  | cons y ms ih =>
    have he := Obs.endpoint ho (hm y (List.mem_cons_self ..)).2.1.le
    have hh := ih (fun z hz => hm z (List.mem_cons_of_mem _ hz))
    have hq : (W:ℝ)*q y.w = y.w := by
      unfold q Dyadic.val
      rw [mul_div_cancel₀ _ Wreal.ne']
    change q (y.w*o.bottom y.x+charges o.bottom ms) ≤
        W*(q y.w*o.response (q y.x)+predict o (model ms)) ∧
      W*(q y.w*o.response (q y.x)+predict o (model ms)) ≤ q (y.w*o.top y.x+charges o.top ms)
    rw [mul_add,← mul_assoc,hq,qadd,qadd,qmul,qmul]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left he.1 (Nat.cast_nonneg _)) hh.1,
      add_le_add (mul_le_mul_of_nonneg_left he.2 (Nat.cast_nonneg _)) hh.2⟩

theorem primal (h : exhibit rows ms U) : q U ∈ possible rows := by
  refine ⟨model ms,active_model h.1,?_⟩
  intro o ho
  obtain ⟨hv,h1,h2⟩ := h.2 o ho
  have hl := qmono.mpr h1
  have hu := qmono.mpr h2
  rw [qmul,qadd,qmul] at hl
  rw [qadd,qmul,qmul] at hu
  have he := charge_bounds hv h.1.2
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ Wreal <;>
    linarith only [hl,hu,he.1,he.2]

theorem enclosed (h : covered pos neg 0 W) (hg : force rows pos neg L)
    (hu : exhibit rows ms U) : q L ≤ discrepancy rows ∧ discrepancy rows ≤ q U := by
  have hl : ∀ ε ∈ possible rows, q L ≤ ε := fun _ he => dual h hg he
  have ha := primal hu
  exact ⟨le_csInf ⟨q U, ha⟩ hl,csInf_le ⟨q L,hl⟩ ha⟩

end PulseThermal.Joint
