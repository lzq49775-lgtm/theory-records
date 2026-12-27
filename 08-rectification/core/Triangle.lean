import Secants

/-! Local two-triangle interpolation.  The only tests required are 2 x 2
quadratic-form sign tests in the two triangles.  We keep the increments
of the primitive in the test, so that no floating division is required. -/

namespace Diode.Aux
noncomputable section

def cone (a b c : ℝ) : Prop :=
  a ≤ 0 ∧ c ≤ 0 ∧ b^2 ≤ 4*a*c

theorem quadratic {a b c : ℝ} (h : cone a b c) (x y : ℝ) :
    a*x^2 + b*x*y + c*y^2 ≤ 0 := by
  rcases h with ⟨ha,hc,hd⟩
  rcases ha.eq_or_lt with he|hn
  · have hb : b=0 := by nlinarith [show b^2 ≤ 0 by simpa [he] using hd]
    rw [he,hb]
    simpa using mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg y)
  · have h₁ := mul_le_mul_of_nonneg_right hd (sq_nonneg y)
    have h₂ := sq_nonneg (2*a*x+b*y)
    have h₃ : 0 ≤ (4*a)*(a*x^2 + b*x*y + c*y^2) := by linarith only [h₁,h₂]
    exact nonpos_of_mul_nonneg_right h₃ (by linarith)

def VecCone (l n : ℝ) (P Q R : Pair) : Prop :=
  cone (l*(Q.1-P.1)) (l*(R.1-P.1)+n*(Q.2-P.2)) (n*(R.2-P.2))

theorem bilinear {l n : ℝ} {P Q R : Pair} (h : VecCone l n P Q R) (x y : ℝ) :
    l*x*((Q.1-P.1)*x+(R.1-P.1)*y) +
    n*y*((Q.2-P.2)*x+(R.2-P.2)*y) ≤ 0 := by
  linarith only [quadratic h x y]

/-- The first number is the coordinate at the lower edge, the second at
the upper one. The interpolation is affine in each closed triangle. -/
def piece (p q r s x y : ℝ) :=
  p + (q-p)*x + (r-p)*y + (s+p-q-r)*hp 1 (x+y)

def interp (P Q R S : Pair) (x y : ℝ) : Pair :=
  (piece P.1 Q.1 R.1 S.1 x y, piece P.2 Q.2 R.2 S.2 x y)

def blend (P Q : Pair) (x : ℝ) : Pair :=
  (P.1+(Q.1-P.1)*x, P.2+(Q.2-P.2)*x)

theorem bottom (P Q R S : Pair) {x : ℝ} (h : x ≤ 1) :
    interp P Q R S x 0 = blend P Q x := by
  simp only [interp,piece,blend,add_zero,hp_low h,mul_zero]

theorem top (P Q R S : Pair) {x : ℝ} (h : 0 ≤ x) :
    interp P Q R S x 1 = blend R S x := by
  simp only [interp,piece,blend,hp_high (show 1 ≤ x+1 by linarith)]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

theorem west (P Q R S : Pair) {y : ℝ} (h : y ≤ 1) :
    interp P Q R S 0 y = blend P R y := by
  simp only [interp,piece,blend,zero_add,add_zero,hp_low h,mul_zero]

theorem east (P Q R S : Pair) {y : ℝ} (h : 0 ≤ y) :
    interp P Q R S 1 y = blend Q S y := by
  simp only [interp,piece,blend,hp_high (show 1 ≤ 1+y by linarith)]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

private theorem hinge (i j : ℝ) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ hp 1 j - hp 1 i = t * (j-i) := by
  have step {a b : ℝ} (h : a < b) :
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ hp 1 b - hp 1 a = t*(b-a) := by
    have hd := sub_pos.mpr h
    refine ⟨_, div_nonneg (sub_nonneg.mpr (hp_mono 1 h.le)) hd.le,
      (div_le_one hd).mpr ?_, (div_mul_cancel₀ _ hd.ne').symm⟩
    rcases le_total b 1 with g | g
    · rw [hp_low g,hp_low (h.le.trans g)]
      linarith
    · rw [hp_high g]
      have : a-1 ≤ hp 1 a := le_max_left _ _
      linarith
  rcases lt_trichotomy i j with h | h | h
  · exact step h
  · exact ⟨0,le_refl _,zero_le_one,by rw [h];ring⟩
  · obtain ⟨t,ht,ht',r⟩ := step h
    exact ⟨t,ht,ht',by linarith only [r]⟩

private theorem piece_sub (p q r s x y X Y t : ℝ)
    (h : hp 1 (X+Y) - hp 1 (x+y) = t * ((X+Y)-(x+y))) :
    piece p q r s X Y - piece p q r s x y =
      (1-t)*((q-p)*(X-x)+(r-p)*(Y-y)) -
        t*((r-s)*(X-x)+(q-s)*(Y-y)) := by
  unfold piece
  have hp' : hp 1 (X+Y) = t * ((X+Y)-(x+y)) + hp 1 (x+y) := by linarith
  rw [hp']
  ring

theorem triangle_pair {l n : ℝ} {P Q R S : Pair}
    (lo : VecCone l n P Q R) (hi : VecCone (-l) (-n) S R Q) (x y X Y : ℝ) :
    l*(X-x)*((interp P Q R S X Y).1-(interp P Q R S x y).1) +
    n*(Y-y)*((interp P Q R S X Y).2-(interp P Q R S x y).2) ≤ 0 := by
  obtain ⟨t,ht,ht',r⟩ := hinge (x+y) (X+Y)
  simp only [interp]
  rw [piece_sub _ _ _ _ x y X Y t r, piece_sub _ _ _ _ x y X Y t r]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (bilinear lo (X-x) (Y-y)),
    mul_nonpos_of_nonneg_of_nonpos ht (bilinear hi (X-x) (Y-y))]

end
end Diode.Aux

