import Triangle

/-! Integer data for a rectangular mesh with a falling diagonal in each cell.
The checker records *increments* of each material primitive on each axis. -/

namespace Diode.Aux
noncomputable section

structure Val where
  f : ℤ
  g : ℤ

def Val.toPair (z : Val) : Pair := ((z.f : ℝ),(z.g : ℝ))

def test (p q : ℤ) (A B C : Val) : Bool :=
  let a := p * (B.f-A.f)
  let b := p * (C.f-A.f) + q * (B.g-A.g)
  let c := q * (C.g-A.g)
  decide (a ≤ 0 ∧ c ≤ 0 ∧ b*b ≤ 4*a*c)

theorem test_sound {p q : ℤ} {A B C : Val} (h : test p q A B C = true) :
    VecCone p q A.toPair B.toPair C.toPair := by
  unfold test at h
  dsimp only at h
  have hh := of_decide_eq_true h
  unfold VecCone cone
  simp only [Val.toPair, pow_two]
  exact_mod_cast hh

def axis (a d i j : ℤ) : Bool :=
  decide (i < j ∧ (j ≤ a ∨ a ≤ i) ∧ (j ≤ d ∨ d ≤ i))

def active (a j : ℤ) : ℤ := if j ≤ a then 0 else 1

def inc (a d i j : ℤ) : Material → ℤ
  | .A => j-i
  | .B => (j-i)*(1+63*(active a j - active d j))
  | .C => (j-i)*(1+63*active a j)

def coord (i j : ℤ) (t : ℝ) : ℝ := (t-i)/(j-i : ℝ)

theorem axis_lt {a d i j : ℤ} (h : axis a d i j = true) : (i:ℝ) < j := by
  have t := of_decide_eq_true h
  exact_mod_cast t.1

theorem coord_range {i j : ℤ} (h : (i : ℝ) < j) {z : ℝ}
    (l : i ≤ z) (r : z ≤ j) : 0 ≤ coord i j z ∧ coord i j z ≤ 1 :=
  ⟨div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right r _)⟩

theorem coord_start (i j : ℤ) : coord i j i = 0 := by simp [coord]

theorem coord_end {i j : ℤ} (h : (i : ℝ) < j) : coord i j j = 1 :=
  div_self (sub_pos.mpr h).ne'

private theorem hp_inc {a i j : ℤ} (h : j ≤ a ∨ a ≤ i)
    {x X : ℝ} (l : i ≤ x) (r : x ≤ j) (l' : i ≤ X) (r' : X ≤ j) :
    hp a X - hp a x = (active a j : ℝ) * (X-x) := by
  unfold active
  split
  · rename_i s
    have t : (j:ℝ) ≤ a := by exact_mod_cast s
    rw [hp_low (r.trans t),hp_low (r'.trans t)]
    simp
  · rename_i s
    have t : (a:ℝ) ≤ i := by exact_mod_cast h.resolve_left s
    rw [hp_high (t.trans l),hp_high (t.trans l')]
    push_cast
    ring

theorem k_inc {a d i j : ℤ} (m : Material) (h : axis a d i j = true)
    {x X : ℝ} (l : i ≤ x) (r : x ≤ j) (l' : i ≤ X) (r' : X ≤ j) :
    law a d 63 m X - law a d 63 m x =
      (inc a d i j m : ℝ) * (coord i j X - coord i j x) := by
  have hj := (sub_pos.mpr (axis_lt h)).ne'
  have ha := hp_inc (of_decide_eq_true h).2.1 l r l' r'
  have hd := hp_inc (of_decide_eq_true h).2.2 l r l' r'
  have he : ((j:ℝ)-i) * (coord i j X - coord i j x) = X-x := by
    unfold coord
    rw [mul_sub, mul_div_cancel₀ _ hj,mul_div_cancel₀ _ hj]
    ring
  cases m with
  | A => simpa only [law, inc, Int.cast_sub] using he.symm
  | B =>
    simp only [inc,law,ramp]
    push_cast
    rw [mul_right_comm, he]
    linarith only [ha,hd]
  | C =>
    simp only [inc,law]
    push_cast
    rw [mul_right_comm, he]
    linarith only [ha]

def cell (i j k l : ℤ) (P Q R S : Val) : Field :=
  fun x y => interp P.toPair Q.toPair R.toPair S.toPair (coord i j x) (coord k l y)

def two (p q : ℤ) (P Q R S : Val) : Bool := test p q P Q R && test (-p) (-q) S R Q

def box (a d i j k l : ℤ) (P Q R S : Val) : Bool :=
  let chk := fun m => two (inc a d i j m) (inc a d k l m) P Q R S
  axis a d i j && axis a d k l && chk .A && chk .B && chk .C

theorem box_sound {a d i j k l : ℤ} {P Q R S : Val}
    (ok : box a d i j k l P Q R S = true) (m : Material) :
    (i:ℝ) < j ∧ (k:ℝ) < l ∧ Safe (law a d 63 m) (cell i j k l P Q R S) i j k l := by
  simp only [box, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨hi,hk⟩,hA⟩,hB⟩,hC⟩ := ok
  have hc : two (inc a d i j m) (inc a d k l m) P Q R S = true := by
    cases m <;> assumption
  simp only [two,Bool.and_eq_true] at hc
  have hlo := test_sound hc.1
  have hhi := test_sound hc.2
  rw [Int.cast_neg, Int.cast_neg] at hhi
  refine ⟨axis_lt hi, axis_lt hk, ?_⟩
  intro x y X Y hx hx' hy hy' hX hX' hY hY'
  unfold sec cell
  rw [k_inc m hi hx hx' hX hX', k_inc m hk hy hy' hY hY']
  exact triangle_pair hlo hhi _ _ _ _

end
end Diode.Aux

