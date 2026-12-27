import Series
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Positivity

/-! Elementary facts about an arbitrary positive finite table of step laws. -/
namespace Diode.Bands
noncomputable section

variable {T p : ℕ → ℝ} {n i : ℕ} {x X : ℝ}

/-- A finite union of adjacent closed intervals. -/
theorem traverse {P : ℝ → ℝ → Prop} (_ht : StrictMono T)
    (join : ∀ a b c, a < b → b < c → P a b → P b c → P a c)
    (step : ∀ i < n, ∀ a b, T i ≤ a → a < b → b ≤ T (i+1) → P a b)
    (hx : T 0 ≤ x) (o : x < X) (hX : X ≤ T n) : P x X := by
  induction n generalizing X with
  | zero => linarith
  | succ n ih =>
    rcases le_or_gt X (T n) with h|h
    · exact ih (fun j k => step j (by omega)) o h
    rcases le_or_gt (T n) x with u|u
    · exact step n (by omega) _ _ u o hX
    exact join _ _ _ u h (ih (fun j k => step j (by omega)) u le_rfl)
      (step n (by omega) _ _ le_rfl h hX)

/-- Append a positive affine tail. -/
def lines (T p : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, z => z
  | i+1,z => lines T p i (min z (T i)) + p i * max (z-T i) 0

private theorem leftTail (p : ℕ → ℝ) (h : x ≤ T i) :
    lines T p (i+1) x = lines T p i x := by
  simp [lines,min_eq_left h,max_eq_right (sub_nonpos.mpr h)]

private theorem rightTail (p : ℕ → ℝ) (h : T i ≤ x) :
    lines T p (i+1) x = lines T p i (T i)+p i*(x-T i) := by
  simp only [lines,min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

theorem lines_strict (T : ℕ → ℝ) (hp : ∀ i, 0 < p i) (n : ℕ) : StrictMono (lines T p n) := by
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
    intro x y o
    rcases le_or_gt y (T n) with h|h
    · rw [leftTail p h,leftTail p (o.le.trans h)]
      exact ih o
    rw [rightTail p h.le]
    rcases le_or_gt (T n) x with a|a
    · rw [rightTail p a]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (sub_lt_sub_right o _) (hp n))
    rw [leftTail p a.le]
    exact (ih a).trans (lt_add_of_pos_right _ (mul_pos (hp n) (sub_pos.mpr h)))

theorem lines_onto (T : ℕ → ℝ) (hp : ∀ i, 0 < p i) (n : ℕ) :
    Function.Surjective (lines T p n) := by
  induction n with
  | zero => exact fun x => ⟨x,rfl⟩
  | succ n ih =>
    intro y
    rcases le_total y (lines T p n (T n)) with h|h
    · obtain ⟨x,rfl⟩ := ih y
      exact ⟨x,leftTail p ((lines_strict T hp n).le_iff_le.mp h)⟩
    · let x := (y-lines T p n (T n))/p n
      have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr h) (hp n).le
      refine ⟨T n+x,?_⟩
      rw [rightTail p (le_add_of_nonneg_right hx),add_sub_cancel_left]
      unfold x
      rw [mul_div_cancel₀ _ (hp n).ne',add_sub_cancel]

def iso (T p : ℕ → ℝ) (hp : ∀ i, 0 < p i) (n : ℕ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (lines_strict T hp n) (lines_onto T hp n)

theorem linear (ht : StrictMono T) (p : ℕ → ℝ) (hi : i < n)
    (hx : T i ≤ x) (hx' : x ≤ T (i+1)) (hX : T i ≤ X) (hX' : X ≤ T (i+1)) :
    lines T p n X - lines T p n x = p i*(X-x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · rw [leftTail p (hX'.trans (ht.monotone h)),leftTail p (hx'.trans (ht.monotone h))]
      exact ih h
    · subst n
      rw [rightTail p hx,rightTail p hX]
      ring

/-- Only entries with column less than N are used as physical bands.
The arrays are extended to the right for notational convenience. -/
structure Table (ι : Type) where
  N : ℕ
  pos : 0 < N
  T : ℕ → ℝ
  zero : T 0 = 0
  ordered : StrictMono T
  k : ι → ℕ → ℝ
  kp : ∀ m j, 0 < k m j

namespace Table
variable {ι : Type} (d : Table ι)

def L := d.T d.N
def K (m : ι) := lines d.T (d.k m) d.N

theorem Lpos : 0 < d.L := by
  have h := d.ordered d.pos
  rwa [d.zero] at h

theorem strict (m : ι) : StrictMono (d.K m) := lines_strict _ (d.kp m) _
theorem cont (m : ι) : Continuous (d.K m) := (iso _ _ (d.kp m) d.N).continuous

theorem cell (m : ι) (hi : i < d.N) (hx : d.T i ≤ x) (hx' : x ≤ d.T (i+1))
    (hX : d.T i ≤ X) (hX' : X ≤ d.T (i+1)) :
    d.K m X - d.K m x = d.k m i*(X-x) :=
  linear d.ordered _ hi hx hx' hX hX'

variable [Fintype ι] [Nonempty ι]

theorem best (i j : ℕ) :
    ∃ m, ∀ m', d.k m' i / d.k m' j ≤ d.k m i / d.k m j := by
  obtain ⟨m,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun m => d.k m i/d.k m j) Finset.univ_nonempty
  exact ⟨m,fun m' => h m' (Finset.mem_univ _)⟩

def pick (i j : ℕ) : ι := Classical.choose (d.best i j)
def A (i j : ℕ) := d.k (d.pick i j) i / d.k (d.pick i j) j
theorem bound (i j : ℕ) (m : ι) : d.k m i / d.k m j ≤ d.A i j :=
  (Classical.choose_spec (d.best i j)) m
theorem Apos (i j : ℕ) : 0 < d.A i j := div_pos (d.kp _ _) (d.kp _ _)
theorem diagonal (i : ℕ) : d.A i i = 1 := div_self (d.kp _ _).ne'

def U (i : ℕ) : ℝ ≃o ℝ := iso d.T (fun j => d.A j i) (fun j => d.Apos j i) d.N
def B (i : ℕ) : ℝ ≃o ℝ := iso d.T (fun j => 1/d.A i j)
  (fun j => one_div_pos.mpr (d.Apos i j)) d.N

theorem upperCell (j : ℕ) (hi : i < d.N) (hx : d.T i ≤ x) (hx' : x ≤ d.T (i+1))
    (hX : d.T i ≤ X) (hX' : X ≤ d.T (i+1)) :
    d.U j X - d.U j x = d.A i j*(X-x) :=
  linear d.ordered (fun k => d.A k j) hi hx hx' hX hX'

theorem lowerCell (j : ℕ) (hi : i < d.N) (hx : d.T i ≤ x) (hx' : x ≤ d.T (i+1))
    (hX : d.T i ≤ X) (hX' : X ≤ d.T (i+1)) :
    d.B j X - d.B j x = 1/d.A j i*(X-x) :=
  linear d.ordered (fun k => 1/d.A j k) hi hx hx' hX hX'

theorem compareU (j : ℕ) (m : ι) (hx : 0 ≤ x) (o : x ≤ X) (hX : X ≤ d.L) :
    (1/d.k m j)*(d.K m X-d.K m x) ≤ d.U j X-d.U j x := by
  rcases o.eq_or_lt with h|h
  · rw [h];simp
  apply traverse (P := fun a b => (1/d.k m j)*(d.K m b-d.K m a) ≤ d.U j b-d.U j a)
    d.ordered _ _ (d.zero.trans_le hx) h hX
  · intro a b c _ _ ha hb;linarith only [ha,hb]
  · intro i hi a b ha hab hb
    rw [d.cell m hi ha (hab.le.trans hb) (ha.trans hab.le) hb,
      d.upperCell j hi ha (hab.le.trans hb) (ha.trans hab.le) hb]
    rw [← mul_assoc,one_div,inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right (d.bound i j m) (sub_nonneg.mpr hab.le)

theorem compareB (j : ℕ) (m : ι) (hx : 0 ≤ x) (o : x ≤ X) (hX : X ≤ d.L) :
    d.B j X-d.B j x ≤ (1/d.k m j)*(d.K m X-d.K m x) := by
  rcases o.eq_or_lt with h|h
  · rw [h];simp
  apply traverse (P := fun a b => d.B j b-d.B j a ≤ (1/d.k m j)*(d.K m b-d.K m a))
    d.ordered _ _ (d.zero.trans_le hx) h hX
  · intro a b c _ _ ha hb;linarith only [ha,hb]
  · intro i hi a b ha hab hb
    rw [d.cell m hi ha (hab.le.trans hb) (ha.trans hab.le) hb,
      d.lowerCell j hi ha (hab.le.trans hb) (ha.trans hab.le) hb]
    rw [← mul_assoc (1/d.k m j),one_div (d.k m j),inv_mul_eq_div]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab.le)
    have z := one_div_le_one_div_of_le (div_pos (d.kp m j) (d.kp m i)) (d.bound j i m)
    rwa [one_div_div] at z

end Table
end
end Diode.Bands

