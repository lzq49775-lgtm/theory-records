import DualLocal
/- A short preliminary link places a leaf on one of the two band boundaries.
   After this move the growing and decaying profiles bracket in opposite orders
   on the two routes. Neither route needs a third material. -/
namespace Diode.Dual
noncomputable section
open Filter Topology
variable {s : Bool} {i j n : ℕ} {x y t z a f r : ℝ}

theorem stepIn (s : Bool) (g : Good t z) (h : j≤n) (ha : 0<a) (hu : a≤1) :
    W z (n-j)*a ≤ K n t z s true ((j:ℝ)+a) - K n t z s true j := by
  rw [cell g true (show j≤2*n by omega) le_rfl (by linarith) (by linarith) (by linarith)]
  rw [add_sub_cancel_left]
  have p := mul_pos (sub_pos.mpr g.2.2) (pow_pos g.2.1 (n-j))
  rcases h.eq_or_lt with k|k
  · subst j; simp [slope,W]
  simp only [slope,if_pos k,w,if_true]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left p.le (coeff g.1 s true).1) ha.le

theorem light (_ht : 1<t) (_hf : 0<f) (hr : 0<r) (hx : 0<x) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), f*(t+1)*z < (1-z)*x*r :=
  Three.near (by fun_prop) (by fun_prop) (by simpa using mul_pos hx hr)

theorem toJ (s : Bool) (h : i<n) (ht : 1<t) (hx : 0<x) (ux : x≤1)
    (hf : 0<f) (hr : 0<r) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Link n t z s (X n i x 0) (J (i+1)) f r := by
  have sm : ∀ᶠ z in 𝓝[>] (0:ℝ), t*((1-z)*z^(n-i))*x*r < f*(1-z) :=
    Three.near (by fun_prop) (by fun_prop)
      (by simpa [zero_pow (show n-i≠0 by omega)] using hf)
  filter_upwards [ev ht,sm,light ht hf hr hx] with z g small big
  have gap' := gap s g (show i+1≤n from h)
  have fI := (falls s true h g hx.le ux le_rfl zero_le_one).1
  have fD := (falls s false h g hx.le ux le_rfl zero_le_one).1
  have hi := mul_le_mul_of_nonneg_right (coeff ht s true).2 (weights n i true g).le
  have lo := le_mul_of_one_le_left (weights n i false g).le (coeff ht s false).1
  have lg : f*((t+1)*z^(i+1)) < w n z false i*x*r := by
    rw [pow_succ];simp only [w,W,Bool.false_eq_true,if_false]
    linarith only [mul_lt_mul_of_pos_right big (pow_pos g.2.1 i)]
  have hg : t*w n z true i*x*r < f*(1-z) := small
  apply mix (box h hx.le ux le_rfl zero_le_one) (boxJ (show i+1≤n from h))
    (by simp only [X,J,Nat.cast_succ];linarith [dim h]) hr true false
  · simp only [dx,dy,J,X,sub_zero]
    simp only [X] at fI
    have a := mul_le_mul_of_nonneg_left gap'.2 hf.le
    rw [Nat.cast_succ] at a fI
    rw [Nat.cast_succ]
    linarith only [a,hg,mul_le_mul_of_nonneg_right hi (mul_pos hx hr).le,
      congrArg (fun v => v*r) fI]
  · simp only [dx,dy,J,X,sub_zero]
    simp only [X] at fD
    have a := mul_le_mul_of_nonneg_left gap'.1 hf.le
    rw [Nat.cast_succ] at a fD
    rw [Nat.cast_succ]
    linarith only [a,lg,mul_le_mul_of_nonneg_right lo (mul_pos hx hr).le,
      congrArg (fun v => v*r) fD]

theorem toM (s : Bool) (h : i<n) (ht : 1<t) (hy : 0<y) (uy : y≤1)
    (ha : 0<a) (ua : a≤1) (hf : 0<f) (hr : 0<r) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Link n t z s (X n i 0 y) (M n (i+1) a) f r := by
  have sm : ∀ᶠ z in 𝓝[>] (0:ℝ), f*t*z*y < a*r :=
    Three.near (by fun_prop) (by fun_prop) (by simpa using mul_pos ha hr)
  filter_upwards [ev ht,sm,light ht hr hf hy] with z g small big
  have hn : i+1≤n := h
  have gap' := (gap s g hn).1
  have fI := (falls s true h g le_rfl zero_le_one hy.le uy).2
  have fD := (falls s false h g le_rfl zero_le_one hy.le uy).2
  have hi := mul_le_mul_of_nonneg_right (coeff ht (!s) true).2 (weights n i true g).le
  have lo := le_mul_of_one_le_left (weights n i false g).le (coeff ht (!s) false).1
  have lg : r*((t+1)*z^(i+1)) < w n z false i*y*f := by
    rw [pow_succ];simp only [w,W,Bool.false_eq_true,if_false]
    linarith only [mul_lt_mul_of_pos_right big (pow_pos g.2.1 i)]
  have hg : f*(t*w n z true i)*y < W z (n-(i+1))*a*r := by
    have p := mul_pos (sub_pos.mpr g.2.2) (pow_pos g.2.1 (n-(i+1)))
    simp only [w,W,if_true,show n-i=n-(i+1)+1 by omega,pow_succ]
    linarith only [mul_lt_mul_of_pos_right small p]
  have dxlo : K n t z s false (((i+1:ℕ):ℝ)+a) - K n t z s false (i+1:ℕ) ≤ (t+1)*z^(i+1) :=
    le_trans (sub_le_sub_right ((tab n t z s).strict false |>.monotone
      (show ((i+1:ℕ):ℝ)+a ≤ L n-((i+1:ℕ):ℝ) by linarith [ext hn])) _) gap'
  have dxhi := stepIn s g hn ha ua
  apply mix (box h le_rfl zero_le_one hy.le uy) (boxM hn ha.le ua)
    (by simp only [X,M,Nat.cast_succ];linarith) hr false true
  · simp only [dx,dy,M,X,sub_zero,Nat.cast_succ] at fD dxlo ⊢
    linarith only [mul_le_mul_of_nonneg_right dxlo hr.le,lg,
      mul_le_mul_of_nonneg_right lo (mul_pos hy hf).le,congrArg (fun v => f*v) fD]
  · simp only [dx,dy,M,X,sub_zero,Nat.cast_succ] at fI dxhi ⊢
    linarith only [mul_le_mul_of_nonneg_right dxhi hr.le,hg,
      mul_le_mul_of_nonneg_right hi (mul_pos hy hf).le,congrArg (fun v => f*v) fI]

end
end Diode.Dual
