import Swing.Network

/-! Relative observations, worst relative swing error, and attainment for
arbitrary estimators via the intersection of scalar decision intervals. -/
noncomputable section
open Set
namespace PulseThermal.Swing

def close (e z x : ℝ) := |x-z| ≤ e*z
def fits (i j : ℕ) (e x y : ℝ) (L : Net) :=
  0 < response L wave ∧ close e (response L (tick i)) x ∧ close e (response L (tick j)) y

def safe (i j : ℕ) (e r : ℝ) (E : ℝ → ℝ → ℝ) :=
  ∀ L x y, fits i j e x y L → |E x y - response L wave| ≤ r * response L wave

def grid (i j : ℕ) := 0 < i ∧ i < j ∧ j ≤ 20

def ratios (i j : ℕ) (e : ℝ) : Set ℝ :=
  {t | ∃ L N x y, fits i j e x y L ∧ fits i j e x y N ∧
       t = (response L wave - response N wave)/(response L wave + response N wave)}

def risk (i j : ℕ) (e : ℝ) := sSup (ratios i j e)

variable {i j : ℕ} {e r x y z a b : ℝ} {L N : Net}

theorem fits.mono {u : ℝ} (h : fits i j e x y L) (he : e ≤ u) :
    fits i j u x y L :=
  ⟨h.1,h.2.1.trans (mul_le_mul_of_nonneg_right he
    (response_nonneg L (tick i) fun _ hx => tick_nonneg _ hx)),
    h.2.2.trans (mul_le_mul_of_nonneg_right he
      (response_nonneg L (tick j) fun _ hx => tick_nonneg _ hx))⟩

theorem ratios.bdd (i j : ℕ) (e : ℝ) : BddAbove (ratios i j e) := by
  refine ⟨1,?_⟩
  rintro _ ⟨L,N,_,_,hL,hN,rfl⟩
  exact (div_le_one (add_pos hL.1 hN.1)).mpr (by linarith only [hN.1])

theorem risk.bound (u : fits i j e x y L) (v : fits i j e x y N) :
    (response L wave - response N wave)/(response L wave + response N wave) ≤ risk i j e :=
  le_csSup (ratios.bdd i j e) ⟨L,N,x,y,u,v,rfl⟩

theorem risk.mono (i j : ℕ) (he : 0 ≤ e) (hr : e ≤ r) : risk i j e ≤ risk i j r := by
  let A := single (1/2) 1 (by constructor <;> norm_num) zero_le_one
  have ha : fits i j e (response A (tick i)) (response A (tick j)) A := by
    apply fits.mono (e:=0) _ he
    refine ⟨?_,by simp [close],by simp [close]⟩
    simpa only [A,response_single,one_mul] using wave_pos (y:=1/2) (by constructor <;> norm_num)
  apply csSup_le (show (ratios i j e).Nonempty from ⟨_,A,A,_,_,ha,ha,rfl⟩)
  rintro _ ⟨_,_,_,_,hL,hN,rfl⟩
  exact risk.bound (hL.mono hr) (hN.mono hr)

theorem safe.bound {E : ℝ → ℝ → ℝ} (h : safe i j e r E) (he : 0 ≤ e) :
    risk i j e ≤ r := by
  let A := single (1/2) 1 (by constructor <;> norm_num) zero_le_one
  have ha : fits i j e (response A (tick i)) (response A (tick j)) A := by
    apply fits.mono (e:=0) _ he
    refine ⟨?_,by simp [close],by simp [close]⟩
    simpa only [A,response_single,one_mul] using wave_pos (y:=1/2) (by constructor <;> norm_num)
  apply csSup_le (show (ratios i j e).Nonempty from ⟨_,A,A,_,_,ha,ha,rfl⟩)
  rintro _ ⟨L,N,x,y,hL,hN,rfl⟩
  rw [div_le_iff₀ (add_pos hL.1 hN.1)]
  linarith only [(abs_le.mp (h _ _ _ hL)).1,(abs_le.mp (h _ _ _ hN)).2]

theorem minimax (i j : ℕ) (he : 0 ≤ e) :
    IsLeast {r | ∃ E, safe i j e r E} (risk i j e) := by
  let D (x y : ℝ) := {u | ∃ L, fits i j e x y L ∧ u = (1-risk i j e)*response L wave}
  refine ⟨⟨fun x y => sSup (D x y),?_⟩,?_⟩
  · intro L x y hl
    have h : (1-risk i j e)*response L wave ∈ D x y := ⟨L,hl,rfl⟩
    have b : (1+risk i j e)*response L wave ∈ upperBounds (D x y) := by
      rintro _ ⟨N,hn,rfl⟩
      have hq := (div_le_iff₀ (add_pos hn.1 hl.1)).mp (risk.bound hn hl)
      linarith only [hq]
    have lo := le_csSup (show BddAbove (D x y) from ⟨_,b⟩) h
    have hi := csSup_le (show (D x y).Nonempty from ⟨_,h⟩) b
    rw [abs_le]
    constructor <;> linarith only [lo,hi]
  · rintro r ⟨E,h⟩
    exact h.bound he

theorem overlap (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : (1-e)*a ≤ (1+e)*b) (h2 : (1-e)*b ≤ (1+e)*a) :
    ∃ x, close e a x ∧ close e b x := by
  refine ⟨max ((1-e)*a) ((1-e)*b),?_,?_⟩
  · rw [close,abs_le]
    have h := max_le (show (1-e)*a ≤ (1+e)*a by linarith [mul_nonneg he ha]) h2
    constructor <;> linarith only [h,le_max_left ((1-e)*a) ((1-e)*b)]
  · rw [close,abs_le]
    have h := max_le h1 (show (1-e)*b ≤ (1+e)*b by linarith [mul_nonneg he hb])
    constructor <;> linarith only [h,le_max_right ((1-e)*a) ((1-e)*b)]

/-- A and B are positive magnitudes. The second reading enters with a minus sign. -/
def estimator (a b x y : ℝ) := a*x-b*y

def band (i j : ℕ) (e a b r : ℝ) :=
  ∀ y ∈ OpenUnit, (1-r)*wave y ≤ a*(1-e)*tick i y - b*(1+e)*tick j y ∧
    a*(1+e)*tick i y - b*(1-e)*tick j y ≤ (1+r)*wave y

theorem band.with_floor (h : band i j e a b r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {dx dy : ℝ}
    (hx : |x - response L (tick i)| ≤ e*response L (tick i) + dx)
    (hy : |y - response L (tick j)| ≤ e*response L (tick j) + dy) :
    |estimator a b x y - response L wave| ≤ r*response L wave + a*dx + b*dy := by
  have hlo := response_mono L (f := fun u => (1-r)*wave u)
    (g := fun u => a*(1-e)*tick i u - b*(1+e)*tick j u) (fun u hu => (h u hu).1)
  have hhi := response_mono L (g := fun u => (1+r)*wave u)
    (f := fun u => a*(1+e)*tick i u - b*(1-e)*tick j u) (fun u hu => (h u hu).2)
  simp only [response_sub,response_mul] at hlo hhi
  obtain ⟨xa,xb⟩ := abs_le.mp hx
  obtain ⟨ya,yb⟩ := abs_le.mp hy
  rw [estimator,abs_le]
  constructor
  · linarith only [hlo,mul_le_mul_of_nonneg_left xa ha,mul_le_mul_of_nonneg_left yb hb]
  · linarith only [hhi,mul_le_mul_of_nonneg_left xb ha,mul_le_mul_of_nonneg_left ya hb]

theorem band.safe (h : band i j e a b r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    safe i j e r (estimator a b) := by
  intro L x y hc
  simpa only [mul_zero,add_zero] using h.with_floor ha hb (dx:=0) (dy:=0)
    (L:=L) (x:=x) (y:=y) (by simpa only [add_zero] using hc.2.1)
    (by simpa only [add_zero] using hc.2.2)

theorem interval {v w f : ℝ} (hr : 0 ≤ r) (hs : r < 1) (hw : 0 ≤ w)
    (h : |v-w| ≤ r*w + f) :
    max 0 ((v-f)/(1+r)) ≤ w ∧ w ≤ (v+f)/(1-r) := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  exact ⟨max_le hw ((div_le_iff₀ (by positivity : 0 < 1+r)).mpr (by linarith)),
    (le_div_iff₀ (sub_pos.mpr hs)).mpr (by linarith)⟩

end PulseThermal.Swing
