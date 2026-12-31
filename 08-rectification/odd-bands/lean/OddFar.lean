import OddLocal
namespace Diode.Odd
noncomputable section
open Material Bands Filter Topology
variable {j n : ℕ} {t z a f r : ℝ}

theorem farLinks (h : 0<j) (k : j≤n) (ht : 1<t) (ha : 0<a) (ha' : a≤1)
    (hr : 0<r) (o : r ≤ f) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), Link n t z (O n) (M n j a) f r ∧ Link n t z (J j) (H n) f r := by
  have lo : ∀ᶠ z in 𝓝[>] (0:ℝ), (1-z^j)+(t+1)*z^j < t*(1-z^j) :=
    Three.near (by fun_prop) (by fun_prop) (by simpa [zero_pow h.ne'] using ht)
  have hi : ∀ᶠ z in 𝓝[>] (0:ℝ), f*z < r*(1-z)*a :=
    Three.near (by fun_prop) (by fun_prop) (by simpa using mul_pos hr ha)
  filter_upwards [ev ht,lo,hi] with z g small big
  have j₀ : 0 < (j:ℝ) := Nat.cast_pos.mpr h
  have en := ext k
  have lp : 0 ≤ L n := by linarith
  have m := boxM k ha.le ha'
  have ja : (j:ℝ)+a ≤ L n-j := by linarith
  have aux (b : Material) := revDrop g b (le_refl 0) j₀.le (show (j:ℝ) ≤ L n by linarith)
  have A₀ := aux A
  have B₀ := aux B
  have C₀ := aux C
  simp only [flip,Three.flip,sub_zero,zeroK] at A₀ B₀ C₀
  obtain ⟨pa,pb,pc⟩ := pref g k
  obtain ⟨ga,gb⟩ := gap g k
  have sb : K n t z B ((j:ℝ)+a) ≤ K n t z B (L n-j) := (tab n t z).strict B |>.monotone ja
  have qa : K n t z A (L n)-K n t z A j < K n t z A j := by
    linarith only [B₀,ga,pa,pb,small]
  have qb : K n t z B ((j:ℝ)+a) < K n t z B (L n)-K n t z B (L n-j) := by
    linarith only [A₀,gb,sb,pa,pb,small]
  have slopeC : slope n t z C j = W z (n-j) := by
    rcases k.eq_or_lt with e|e
    · subst j;simp [slope,W]
    · simp [slope,e]
  have step := cell g C (show j≤2*n by omega) (le_refl (j:ℝ)) (by linarith)
    (show (j:ℝ) ≤ j+a by linarith) (by linarith)
  rw [slopeC] at step
  have pk : 0 < K n t z C j := by
    have u := (tab n t z).strict C j₀
    change K n t z C 0 < K n t z C j at u
    rwa [zeroK] at u
  have q : f*K n t z C j < (K n t z C ((j:ℝ)+a)-K n t z C j)*r := by
    rw [step,pc,pow_succ]
    unfold W
    linarith only [mul_lt_mul_of_pos_right big (pow_pos g.2.1 (n-j)),
      mul_pos (hr.trans_le o) (pow_pos g.2.1 (n+1))]
  have q' : K n t z C ((j:ℝ)+a) ≤ K n t z C (L n) :=
    (tab n t z).strict C |>.monotone (ja.trans (sub_le_self _ j₀.le))
  have p : 0 < K n t z A j := by
    have w : K n t z A 0 < K n t z A j := (tab n t z).strict A j₀
    rwa [zeroK] at w
  constructor
  · apply mix (show InBox n (O n) from ⟨le_rfl,lp,lp,le_rfl⟩) m
      (show L n-j < L n by linarith) hr B C
    · simp only [dx,dy,M,O,zeroK]
      rw [A₀] at qb ⊢
      linarith only [mul_lt_mul_of_pos_right qb hr,mul_le_mul_of_nonneg_right o p.le]
    · simp only [dx,dy,M,O,zeroK,C₀]
      linarith only [q,mul_pos pk hr]
  · apply mix (boxJ k) (show InBox n (H n) from ⟨lp,le_rfl,le_rfl,lp⟩) j₀ hr A C
    · simp only [dx,dy,H,J,zeroK]
      linarith only [mul_lt_mul_of_pos_right qa hr,mul_le_mul_of_nonneg_right o p.le]
    · simp only [dx,dy,H,J,zeroK]
      linarith only [q,mul_le_mul_of_nonneg_right q' hr.le]

theorem centerLink (g : Good t z) (n : ℕ) (ha : 0<a) (ha' : a≤1/2) :
    Link n t z (M n n a) (turn n (M n n a)) (1-2*a) 1 := by
  have p := boxM (le_refl n) ha.le (show a≤1 by linarith)
  have b := single (t:=t) (z:=z) p p.turn_in C (1/(1-z)) (by exact one_div_pos.mpr (sub_pos.mpr g.2.2))
  have step (x y : ℝ) (l : n≤x) (u : x≤n+1) (l' : n≤y) (u' : y≤n+1) :=
    cell g C (show n≤2*n by omega) l u l' u'
  have x : dx n t z (M n n a) (turn n (M n n a)) C = (1-z)*(1-2*a) := by
    simp only [dx,M,turn,L]
    rw [step _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    simp [slope];left;ring
  have y : dy n t z (M n n a) (turn n (M n n a)) C = 1-z := by
    simp only [dy,M,turn,L]
    rw [step _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    simp [slope];ring
  rw [x,y,← mul_assoc,one_div_mul_cancel (sub_pos.mpr g.2.2).ne',one_mul] at b
  exact b
end
end Diode.Odd
