import Swing.Nodes

/-! An affine subinterval of the Chebyshev domain with equal endpoint
values. Interior extrema become physical interpolation sites. -/
noncomputable section
open Set Polynomial Polynomial.Chebyshev
open scoped Real
namespace PulseThermal.Swing.Cycle.Drift

def gap (n : ℕ) : ℝ := π / n
def left (n : ℕ) (a : ℝ) := Real.cos (gap n-a)
def right (a : ℝ) := Real.cos a
def width (n : ℕ) (a : ℝ) := right a + left n a
def inner (n : ℕ) := Finset.Ioo 0 n
def site (n : ℕ) (a : ℝ) (i : ℕ) :=
  (Real.cos (angle n i) - right a) / width n a
def knots (n : ℕ) (a : ℝ) (i : ℕ) :=
  if i=0 then 0 else if i=n then -1 else site n a i

def curve (n : ℕ) (a : ℝ) : ℝ[X] :=
  (P n).comp (C ((right a-1)/2) + C (width n a/2) * X)

variable {n i j : ℕ} {a : ℝ}

theorem gap_pos (hn : 3 ≤ n) : 0 < gap n :=
  div_pos Real.pi_pos (by exact_mod_cast (show 0 < n by omega))

theorem gap_le (hn : 3 ≤ n) : gap n ≤ π/3 := by
  have hp : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hp

theorem half_cos (hn : 3 ≤ n) (ha : a ∈ Icc 0 (gap n)) :
    1/2 ≤ Real.cos a := by
  rw [← Real.cos_pi_div_three]
  have h := ha.2.trans (gap_le hn)
  have hp : π/3 ≤ π := by linarith only [Real.pi_pos]
  exact Real.strictAntiOn_cos.antitoneOn ⟨ha.1,h.trans hp⟩ ⟨by positivity,hp⟩ h

theorem width_ok (hn : 3 ≤ n) (ha : a ∈ Icc 0 (gap n)) : 1 ≤ width n a := by
  have h : gap n-a ∈ Icc 0 (gap n) := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  unfold width right left
  linarith only [half_cos hn ha,half_cos hn h]

theorem width_pos (hn : 3 ≤ n) (ha : a ∈ Icc 0 (gap n)) : 0 < width n a :=
  zero_lt_one.trans_le (width_ok hn ha)

theorem ends (hn : 3 ≤ n) :
    angle n 1 = gap n ∧ angle n (n-1) = π-gap n := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold angle gap
  rw [Nat.cast_one,one_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  exact ⟨rfl,by field_simp; ring⟩

theorem interior_path (hi : i ∈ inner n) : i ∈ path n :=
  Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_Ioo.mp hi).2)

theorem between (hn : 3 ≤ n) (hi : i ∈ inner n) :
    gap n ≤ angle n i ∧ angle n i ≤ π-gap n := by
  obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp hi
  rw [← (ends hn).2,← (ends hn).1]
  have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hi2 : (i:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show i ≤ n-1 by omega)
  have hs : 0 ≤ (n:ℝ) := by positivity
  unfold angle
  rw [Nat.cast_one]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi1 Real.pi_pos.le) hs,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi2 Real.pi_pos.le) hs⟩

theorem site_neg (hn : 3 ≤ n) (ha : a ∈ Ico 0 (gap n)) (hi : i ∈ inner n) :
    site n a i < 0 := by
  have h := between hn hi
  have h1 := angle_mem (by omega) (interior_path hi)
  have h2 := ha.2.trans_le h.1
  exact div_neg_of_neg_of_pos
    (sub_neg.mpr (Real.strictAntiOn_cos ⟨ha.1,h2.le.trans h1.2⟩ h1 h2))
    (width_pos hn ⟨ha.1,ha.2.le⟩)

theorem site_lower (hn : 3 ≤ n) (ha : a ∈ Ioc 0 (gap n)) (hi : i ∈ inner n) :
    -1 < site n a i := by
  have h1 := angle_mem (by omega) (interior_path hi)
  have h2 : angle n i < π-(gap n-a) := by linarith only [(between hn hi).2,ha.1]
  have hc := Real.strictAntiOn_cos h1 ⟨h1.1.trans h2.le,sub_le_self _ (sub_nonneg.mpr ha.2)⟩ h2
  rw [Real.cos_pi_sub] at hc
  rw [site,lt_div_iff₀ (width_pos hn ⟨ha.1.le,ha.2⟩)]
  unfold width left
  linarith only [hc]

theorem site_box (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) (hi : i ∈ inner n) :
    site n a i ∈ Ioo (-1:ℝ) 0 :=
  ⟨site_lower hn ⟨ha.1,ha.2.le⟩ hi,site_neg hn ⟨ha.1.le,ha.2⟩ hi⟩

theorem site_anti (hn : 3 ≤ n) (ha : a ∈ Icc 0 (gap n)) (hi : i ∈ inner n)
    (hj : j ∈ inner n) (hij : i < j) : site n a j < site n a i := by
  have h := anti (by omega) (interior_path hi) (interior_path hj) hij
  unfold node at h
  exact div_lt_div_of_pos_right (sub_lt_sub_right (by linarith only [h]) _) (width_pos hn ha)

theorem at_inner (hi : i ∈ inner n) : knots n a i = site n a i := by
  obtain ⟨h,k⟩ := Finset.mem_Ioo.mp hi
  rw [knots,if_neg h.ne',if_neg k.ne]

theorem end_knot (hn : 0 < n) (a : ℝ) : knots n a n = -1 := by
  simp [knots,hn.ne']

theorem knot_anti (hn : 3 ≤ n) (ha : a ∈ Ioo 0 (gap n)) :
    StrictAntiOn (knots n a) (path n : Set ℕ) := by
  intro i hi j hj hij
  have h1 : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases he : i=0
  · subst i
    rw [show knots n a 0 = 0 by simp [knots]]
    rcases h1.eq_or_lt with h|h
    · rw [h,end_knot (by omega : 0 < n)]
      norm_num
    · have hu : j ∈ inner n := Finset.mem_Ioo.mpr ⟨hij,h⟩
      rw [at_inner hu]
      exact (site_box hn ha hu).2
  have hu : i ∈ inner n := Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [at_inner hu]
  rcases h1.eq_or_lt with h|h
  · rw [h,end_knot (by omega : 0 < n)]
    exact (site_box hn ha hu).1
  · have hv : j ∈ inner n := Finset.mem_Ioo.mpr ⟨by omega,h⟩
    rw [at_inner hv]
    exact site_anti hn ⟨ha.1.le,ha.2.le⟩ hu hv hij

end PulseThermal.Swing.Cycle.Drift
