import ThreeLaw

namespace Diode.Three
noncomputable section
open Material Bands

local instance : Fintype Material := ⟨{A,B,C},by intro m; cases m <;> simp⟩
local instance : Nonempty Material := ⟨A⟩

variable {t z : ℝ}

theorem comparison (ht : 1 < t) (hz : 0 < z) (m : Material) {x y : ℝ}
    (hx : 0 ≤ x) (o : x ≤ y) (hy : y ≤ 3) :
    K t z m y + t*K t z m (3-y) ≤ K t z m x + t*K t z m (3-x) := by
  rcases o.eq_or_lt with h|h
  · rw [h]
  let d := table ht hz
  apply traverse (P := fun a b => K t z m b + t*K t z m (3-b) ≤
    K t z m a + t*K t z m (3-a)) (n := 3) d.ordered
    (fun _ _ _ _ _ p q => q.trans p) _ (d.zero.trans_le hx) h (hy.trans (length ht hz).ge)
  intro i hi a b ha hab hb
  have p : left t z m ≤ t*left t z (flip m) := by
    cases m <;> simp only [left,flip] <;> nlinarith
  have q : left t z (flip m) ≤ t*left t z m := by
    cases m <;> simp only [left,flip] <;> nlinarith
  have u : mid z m ≤ t*mid z m := by
    cases m <;> simp only [mid] <;> nlinarith
  have da : d.T 1 = 1 := Nat.cast_one
  have db : d.T 2 = 2 := Nat.cast_ofNat
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases3 with rfl|rfl|rfl
  · change b ≤ d.T 1 at hb
    rw [da] at hb
    rw [low hb,low (hab.le.trans hb),high (by linarith : 2 ≤ 3-b),
      high (by linarith : 2 ≤ 3-a)]
    linarith only [mul_le_mul_of_nonneg_right p (sub_nonneg.mpr hab.le)]
  · change b ≤ d.T 2 at hb
    rw [da] at ha; rw [db] at hb
    rw [center (ha.trans hab.le) hb,center ha (hab.le.trans hb),
      center (by linarith : 1 ≤ 3-a) (by linarith),center (by linarith : 1 ≤ 3-b) (by linarith)]
    linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hab.le)]
  · rw [db] at ha
    rw [high ha,high (ha.trans hab.le),low (by linarith : 3-a ≤ 1),low (by linarith : 3-b ≤ 1)]
    linarith only [mul_le_mul_of_nonneg_right q (sub_nonneg.mpr hab.le)]

theorem optimal_between (ht : 1 < t) (hz : 0 < z) :
    ∃ S, (table ht hz).Optimal S ∧ 1 ≤ S ∧ S ≤ t := by
  obtain ⟨S,ok,_⟩ := (table ht hz).limit
  have w := ok.2.1.sp
  have e := ok.2.2 _ _ w ok.1 zero_lt_one
  have ge : 1 ≤ S := by
    apply le_trans _ e
    exact (one_le_div (lt_min ok.1 zero_lt_one)).mpr
      ((min_le_left _ _).trans (le_max_left _ _))
  refine ⟨S,ok,ge,?_⟩
  rw [length ht hz] at w
  have hit : S ≤ t*1 := by
    apply w.localCompare (table ht hz).strict (by linarith : 0 < t) (fun a => 3-a)
      (a := 0) (b := 3) _ le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    intro m x y hx o hy
    rw [primitive ht hz m hx,primitive ht hz m (hx.trans o),
      primitive ht hz m (sub_nonneg.mpr hy),primitive ht hz m (sub_nonneg.mpr (o.trans hy))]
    exact comparison ht hz m hx o hy
  simpa using hit

end
end Diode.Three
