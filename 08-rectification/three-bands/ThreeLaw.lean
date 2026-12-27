import NetworkLimit

/-! Three unit intervals. The third row is normalized to have middle slope one.
The auxiliary parameter z may equal zero only in strict polynomial tests.
-/
namespace Diode.Three
noncomputable section
open Material Bands Filter Topology

def left (t z : ℝ) : Material → ℝ
  | A => t
  | B => 1
  | C => z

def mid (z : ℝ) : Material → ℝ
  | A | B => z
  | C => 1

def flip : Material → Material
  | A => B
  | B => A
  | C => C

def K (t z : ℝ) (m : Material) (x : ℝ) : ℝ :=
  if x ≤ 1 then left t z m * x
  else if x ≤ 2 then left t z m + mid z m * (x-1)
  else left t z m + mid z m + left t z (flip m) * (x-2)

variable {t z x : ℝ}

theorem low (h : x ≤ 1) (t z : ℝ) (m : Material) :
    K t z m x = left t z m * x := by simp only [K,if_pos h]

theorem center (h : 1 ≤ x) (k : x ≤ 2) (t z : ℝ) (m : Material) :
    K t z m x = left t z m + mid z m * (x-1) := by
  rcases h.eq_or_lt with e|e
  · subst x; simp [K]
  · simp only [K,if_neg (not_le.mpr e),if_pos k]

theorem high (h : 2 ≤ x) (t z : ℝ) (m : Material) :
    K t z m x = left t z m + mid z m + left t z (flip m) * (x-2) := by
  rcases h.eq_or_lt with e|e
  · subst x; norm_num [K]
  · simp only [K,if_neg (by linarith : ¬ x ≤ 1),if_neg (not_le.mpr e)]

theorem reflected (t z : ℝ) (m : Material) (x : ℝ) :
    K t z (flip m) (3-x) = K t z m 3 - K t z m x := by
  rw [high (by norm_num : (2:ℝ) ≤ 3)]
  rcases le_or_gt x 1 with h|h
  · rw [low h,high (by linarith : 2 ≤ 3-x)]
    cases m <;> simp only [flip,mid] <;> ring
  rcases le_or_gt x 2 with k|k
  · rw [center h.le k,center (by linarith : 1 ≤ 3-x) (by linarith)]
    cases m <;> simp only [flip,mid] <;> ring
  rw [high k.le,low (by linarith : 3-x ≤ 1)]
  ring

theorem continuous_z (t x : ℝ) (m : Material) : Continuous fun z => K t z m x := by
  unfold K
  by_cases h : x ≤ 1 <;> by_cases k : x ≤ 2 <;>
    cases m <;> simp [h,k,left,mid,flip] <;> fun_prop

def table (ht : 1 < t) (hz : 0 < z) : Table Material where
  N := 3
  pos := by decide
  T := fun j => j
  zero := Nat.cast_zero
  ordered := fun _ _ h => Nat.cast_lt.mpr h
  k := fun m j => if j = 0 then left t z m else if j = 1 then mid z m else left t z (flip m)
  kp := by
    have : 0 < t := by linarith
    intro m j
    cases m <;> simp only [left,mid,flip] <;> split_ifs <;> positivity

theorem length (ht : 1 < t) (hz : 0 < z) : (table ht hz).L = 3 := by
  change ((3:ℕ):ℝ) = 3
  norm_num

theorem primitive (ht : 1 < t) (hz : 0 < z) (m : Material) (hx : 0 ≤ x) :
    (table ht hz).K m x = K t z m x := by
  let d := table ht hz
  change lines d.T (d.k m) 3 x = _
  have e0 : d.T 0 = 0 := d.zero
  have e1 : d.T 1 = 1 := Nat.cast_one
  have e2 : d.T 2 = 2 := Nat.cast_ofNat
  have k0 : d.k m 0 = left t z m := rfl
  have k1 : d.k m 1 = mid z m := rfl
  have k2 : d.k m 2 = left t z (flip m) := rfl
  simp only [lines,e0,e1,e2,k0,k1,k2]
  rcases le_or_gt x 1 with h|h
  · rw [low h]
    simp [min_eq_left (show x ≤ 2 by linarith),min_eq_left h,min_eq_right hx,
      max_eq_left hx,max_eq_right (show x-2 ≤ 0 by linarith),max_eq_right (sub_nonpos.mpr h)]
  rcases le_or_gt x 2 with k|k
  · rw [center h.le k]
    norm_num [min_eq_left k,min_eq_right h.le,max_eq_left (sub_nonneg.mpr h.le),
      max_eq_right (sub_nonpos.mpr k)]
  rw [high k.le]
  norm_num [min_eq_right k.le,max_eq_left (sub_nonneg.mpr k.le)]

theorem strict (ht : 1 < t) (hz : 0 < z) (m : Material) {x y : ℝ}
    (hx : 0 ≤ x) (h : x < y) : K t z m x < K t z m y := by
  rw [← primitive ht hz m hx,← primitive ht hz m (hx.trans h.le)]
  exact (table ht hz).strict m h

theorem eventual_pos : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin

theorem near {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a : f 0 < g 0) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), f z < g z :=
  mem_nhdsWithin_of_mem_nhds ((isOpen_lt hf hg).mem_nhds a)

end
end Diode.Three
