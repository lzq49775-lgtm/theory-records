import DualExit
namespace Diode.Dual
noncomputable section
open Bands Filter Topology
variable {j n : ℕ} {t z a f r : ℝ} {s : Bool}

theorem farLinks (s : Bool) (h : 0<j) (k : j≤n) (ht : 1<t) (ha : 0<a) (ha' : a≤1)
    (hr : 0<r) (o : t*r < f) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Link n t z s (O n) (M n j a) f r ∧ Link n t z s (J j) (H n) f r := by
  have lo : ∀ᶠ z in 𝓝[>] (0:ℝ), (t*(1-z^j)+(t+1)*z^j)*r < f*(1-z^j) :=
    Three.near (by fun_prop) (by fun_prop) (by simpa [zero_pow h.ne'] using o)
  have hi : ∀ᶠ z in 𝓝[>] (0:ℝ), f*t*z < (1-z)*a*r :=
    Three.near (by fun_prop) (by fun_prop) (by simpa using mul_pos ha hr)
  filter_upwards [ev ht,lo,hi] with z g small big
  have j₀ : 0 < (j:ℝ) := Nat.cast_pos.mpr h
  have en := ext k
  have lp : 0 ≤ L n := by linarith
  have ja : (j:ℝ)+a ≤ L n-j := by linarith
  have ja' := ja.trans (sub_le_self _ j₀.le)
  have aux (m : Bool) := revDrop (!s) g m (le_refl 0) j₀.le (show (j:ℝ) ≤ L n by linarith)
  simp only [Bool.not_not,sub_zero,zeroK] at aux
  have hf := (mul_pos (zero_lt_one.trans ht) hr).trans o
  have bounds (b : Bool) : 1-z^j ≤ K n t z b false j ∧
      K n t z b false j ≤ t*(1-z^j) ∧ K n t z b true j ≤ t*z^(n-j+1) := by
    have nn := sub_nonneg.mpr (pow_le_one₀ g.2.1.le g.2.2.le (n:=j))
    rw [(pref b g k).1,(pref b g k).2]
    refine ⟨le_mul_of_one_le_left nn (coeff ht b false).1,
      mul_le_mul_of_nonneg_right (coeff ht b false).2 nn,?_⟩
    have p := pow_pos g.2.1 (n-j+1)
    have pos := zero_lt_one.trans_le (coeff ht b true).1
    linarith only [mul_le_mul_of_nonneg_right (coeff ht b true).2 p.le,
      mul_pos pos (pow_pos g.2.1 (n+1))]
  have gap' := (gap s g k).1
  have sb : K n t z s false ((j:ℝ)+a) ≤ K n t z s false (L n-j) :=
    (tab n t z s).strict false |>.monotone ja
  have far (b : Bool) : f*K n t z b true j <
      (K n t z s true ((j:ℝ)+a)-K n t z s true j)*r := by
    have p := (bounds b).2.2
    rw [pow_succ] at p
    have a₀ := stepIn s g k ha ha'
    unfold W at a₀
    linarith only [mul_le_mul_of_nonneg_left p hf.le,
      mul_lt_mul_of_pos_right big (pow_pos g.2.1 (n-j)),mul_le_mul_of_nonneg_right a₀ hr.le]
  have q' : K n t z s true ((j:ℝ)+a) ≤ K n t z s true (L n) :=
    (tab n t z s).strict true |>.monotone ja'
  have p : 0 < K n t z s true j := by
    have w : K n t z s true 0 < K n t z s true j := (tab n t z s).strict true j₀
    rwa [zeroK] at w
  constructor
  · apply mix (show InBox n (O n) from ⟨le_rfl,lp,lp,le_rfl⟩) (boxM k ha.le ha')
      (show L n-j < L n by linarith) hr false true
    · simp only [dx,dy,M,O,zeroK,aux]
      linarith only [small,mul_le_mul_of_nonneg_right (bounds s).2.1 hr.le,
        mul_le_mul_of_nonneg_right gap' hr.le,mul_le_mul_of_nonneg_right sb hr.le,
        mul_le_mul_of_nonneg_left (bounds (!s)).1 hf.le]
    · simp only [dx,dy,M,O,zeroK,aux]
      linarith only [far (!s),mul_pos p hr]
  · apply mix (boxJ k) (show InBox n (H n) from ⟨lp,le_rfl,le_rfl,lp⟩) j₀ hr false true
    · simp only [dx,dy,H,J,zeroK]
      linarith only [small,mul_le_mul_of_nonneg_right (bounds (!s)).2.1 hr.le,
        mul_le_mul_of_nonneg_right gap' hr.le,
        congrArg (fun x => x*r) (aux false),mul_le_mul_of_nonneg_left (bounds s).1 hf.le]
    · simp only [dx,dy,H,J,zeroK]
      linarith only [far s,mul_le_mul_of_nonneg_right q' hr.le]

theorem centerLink (g : Good t z) (n : ℕ) (ha : 0<a) (ha' : a≤1/2) :
    Link n t z true (M n n a) (turn n (M n n a)) (1-2*a) 1 := by
  have p := boxM (le_refl n) ha.le (show a≤1 by linarith)
  have b := single (t:=t) (z:=z) (s:=true) p p.turn_in true (1/(1-z)) (by exact one_div_pos.mpr (sub_pos.mpr g.2.2))
  have step (x y : ℝ) (l : n≤x) (u : x≤n+1) (l' : n≤y) (u' : y≤n+1) :=
    cell (s:=true) g true (show n≤2*n by omega) l u l' u'
  have x : dx n t z true (M n n a) (turn n (M n n a)) true = (1-z)*(1-2*a) := by
    simp only [dx,M,turn,L]
    rw [step _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    simp [slope];left;ring
  have y : dy n t z true (M n n a) (turn n (M n n a)) true = 1-z := by
    simp only [dy,M,turn,L]
    rw [step _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    simp [slope];ring
  rw [x,y,← mul_assoc,one_div_mul_cancel (sub_pos.mpr g.2.2).ne',one_mul] at b
  exact b
end
end Diode.Dual
