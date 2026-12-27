import PulseThermal.FixedGrid

/-! Signed interval tests on the same integer mesh as the timing table. -/
noncomputable section
open Set
namespace PulseThermal.Grid

structure Band where
  low : ℤ
  high : ℤ

namespace Band

def value (k : ℤ) := (k : ℝ) / S
def Holds (I : Band) (x : ℝ) : Prop := value I.low ≤ x ∧ x ≤ value I.high

def range (l r : ℕ) : Band := ⟨l,r⟩
def pin (x : ℕ) : Band := range x x
def mlo (i j : ℤ) := (i*j)/(S:ℤ)
def mhi (i j : ℤ) := mlo i j + 1

instance : Add Band := ⟨fun I J => ⟨I.low+J.low,I.high+J.high⟩⟩
instance : Sub Band := ⟨fun I J => ⟨I.low-J.high,I.high-J.low⟩⟩
instance : Mul Band := ⟨fun I J =>
  ⟨min (min (mlo I.low J.low) (mlo I.low J.high)) (min (mlo I.high J.low) (mlo I.high J.high)),
   max (max (mhi I.low J.low) (mhi I.low J.high)) (max (mhi I.high J.low) (mhi I.high J.high))⟩⟩

variable {I J : Band} {x y : ℝ}

theorem nat_value (k : ℕ) : value (k:ℤ) = v k := by simp [value,v,Dyadic.val]
theorem zero : value 0 = 0 := by simp [value]
theorem mono {i j : ℤ} : value i ≤ value j ↔ i ≤ j := by
  rw [value,value,div_le_div_iff_of_pos_right Sr,Int.cast_le]
theorem strict {i j : ℤ} : value i < value j ↔ i < j := lt_iff_lt_of_le_iff_le mono

theorem contains {a b : ℕ} (h : x ∈ Icc (v a) (v b)) : (range a b).Holds x := by
  change value (a:ℤ) ≤ x ∧ x ≤ value (b:ℤ)
  rw [nat_value,nat_value]
  exact h

theorem pinned (a : ℕ) : (pin a).Holds (v a) := contains ⟨le_rfl,le_rfl⟩

theorem Holds.lt (hx : I.Holds x) (hy : J.Holds y) (h : I.high < J.low) : x < y :=
  hx.2.trans_lt ((strict.mpr h).trans_le hy.1)

theorem Holds.pos (hx : I.Holds x) (h : 0 < I.low) : 0 < x :=
  zero.symm.trans_lt ((strict.mpr h).trans_le hx.1)

theorem Holds.add (hx : I.Holds x) (hy : J.Holds y) : (I+J).Holds (x+y) := by
  change value (I.low+J.low) ≤ _ ∧ _ ≤ value (I.high+J.high)
  simp only [value,Int.cast_add,add_div]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem Holds.sub (hx : I.Holds x) (hy : J.Holds y) : (I-J).Holds (x-y) := by
  change value (I.low-J.high) ≤ _ ∧ _ ≤ value (I.high-J.low)
  simp only [value,Int.cast_sub,sub_div]
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem endpoints (a b : ℤ) :
    value (mlo a b) ≤ value a * value b ∧ value a * value b ≤ value (mhi a b) := by
  have hs : (0:ℤ) < S := by exact_mod_cast Spos
  simp only [value,div_mul_div_comm,← div_div,div_le_div_iff_of_pos_right Sr]
  constructor
  · rw [le_div_iff₀ Sr]
    exact_mod_cast Int.ediv_mul_le (a*b) hs.ne'
  · rw [div_le_iff₀ Sr]
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (a*b) hs).le

theorem corners {L U l r a b : ℝ} (hx : l ≤ x ∧ x ≤ r) (hy : a ≤ y ∧ y ≤ b)
    (h₁ : l*a ∈ Icc L U) (h₂ : l*b ∈ Icc L U)
    (h₃ : r*a ∈ Icc L U) (h₄ : r*b ∈ Icc L U) : x*y ∈ Icc L U := by
  have row (t : ℝ) (ha : t*a ∈ Icc L U) (hb : t*b ∈ Icc L U) : t*y ∈ Icc L U := by
    rcases le_total 0 t with ht|ht
    · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_left hy.1 ht),
        (mul_le_mul_of_nonneg_left hy.2 ht).trans hb.2⟩
    · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_left hy.2 ht),
        (mul_le_mul_of_nonpos_left hy.1 ht).trans ha.2⟩
  have hl := row l h₁ h₂
  have hr := row r h₃ h₄
  rcases le_total 0 y with hz|hz
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hx.1 hz),
      (mul_le_mul_of_nonneg_right hx.2 hz).trans hr.2⟩
  · exact ⟨hr.1.trans (mul_le_mul_of_nonpos_right hx.2 hz),
      (mul_le_mul_of_nonpos_right hx.1 hz).trans hl.2⟩

theorem Holds.mul (hx : I.Holds x) (hy : J.Holds y) : (I*J).Holds (x*y) := by
  have h {a b : ℤ} (hl : (I*J).low ≤ mlo a b) (hu : mhi a b ≤ (I*J).high) :
      value a * value b ∈ Icc (value (I*J).low) (value (I*J).high) :=
    ⟨(mono.mpr hl).trans (endpoints a b).1,(endpoints a b).2.trans (mono.mpr hu)⟩
  exact corners hx hy
    (h ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
    (h ((min_le_left _ _).trans (min_le_right _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
    (h ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
    (h ((min_le_right _ _).trans (min_le_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))

end Band
end PulseThermal.Grid
