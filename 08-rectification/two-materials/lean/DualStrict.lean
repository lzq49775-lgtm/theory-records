import DualSP
namespace Diode.Dual
noncomputable section
open Bands Filter Topology
variable {x y u v t z S : ℝ} {n : ℕ}

theorem justAbove {K : Bool → ℝ → ℝ} (mono : ∀ m, StrictMono (K m)) (hy : v<y)
    (l h : Bool) (lo : K l u - K l x < K l y - K l v)
    (hi : K h y - K h v < K h u - K h x) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), SP K x u y v (1+a) 1 := by
  let A := K l u - K l x
  let B := K l y - K l v
  let C := K h u - K h x
  let D := K h y - K h v
  have b : 0<B := sub_pos.mpr (mono l hy)
  have d : 0<D := sub_pos.mpr (mono h hy)
  change A < B at lo
  change D < C at hi
  have p : 0<C*B-A*D := by
    linarith only [mul_lt_mul_of_pos_right hi b,mul_lt_mul_of_pos_right lo d]
  have q : ∀ᶠ a in 𝓝[>] (0:ℝ), (1+a)*D<C :=
    Three.near (by fun_prop) (by fun_prop) (by simpa using hi)
  filter_upwards [Three.eventual_pos,q] with a ha w
  let r := (C-(1+a)*D)/(C*B-A*D)
  let s := ((1+a)*B-A)/(C*B-A*D)
  have e : 0<r := div_pos (sub_pos.mpr w) p
  have k : 0<s := div_pos (by linarith only [lo,mul_pos ha b]) p
  have net := SP.parallel (SP.link (K:=K) l r e x u y v) (SP.link h s k x u y v)
  change SP K x u y v (r*A+s*C) (r*B+s*D) at net
  have a₁ : r*A+s*C=1+a := by unfold r s;field_simp;ring
  have a₂ : r*B+s*D=1 := by unfold r s;field_simp;ring
  rwa [a₁,a₂] at net

theorem strictSP (hn : 0<n) (g : Good t z) (opt : (tab n t z true).Optimal S) : 1<S := by
  have mono : ∀ m, StrictMono (K n t z true m) := (tab n t z true).strict
  have lenL : 1 < L n := by unfold L; linarith [(show 0<(n:ℝ) from Nat.cast_pos.mpr hn)]
  have base (s m : Bool) := cell (s:=s) (n:=n) g m (Nat.zero_le _)
    (le_refl ((0:ℕ):ℝ)) (by simp) (show ((0:ℕ):ℝ) ≤ 1 by simp) (by simp)
  have rev (m : Bool) := revDrop false g m (n:=n) (x:=0) (y:=1) le_rfl zero_le_one lenL.le
  have A : K n t z true false 1 - K n t z true false 0 <
      K n t z true false (L n)-K n t z true false (L n-1) := by
    have b := base true false
    have c₀ := base false false
    have r := rev false
    simp only [slope,if_pos hn,c,Nat.cast_zero,sub_zero,Bool.not_false,
      Bool.true_eq_false,if_false,if_true,mul_one,one_mul] at b c₀ r
    linarith only [b,c₀,r,mul_lt_mul_of_pos_right g.1
      (show 0<w n z false 0 from mul_pos (sub_pos.mpr g.2.2) (pow_pos g.2.1 _))]
  have D : K n t z true true (L n)-K n t z true true (L n-1) <
      K n t z true true 1 - K n t z true true 0 := by
    have b := base true true
    have c₀ := base false true
    have r := rev true
    simp only [slope,if_pos hn,c,Nat.cast_zero,sub_zero,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,mul_one,one_mul] at b c₀ r
    linarith only [b,c₀,r,mul_lt_mul_of_pos_right g.1
      (show 0<w n z true 0 from mul_pos (sub_pos.mpr g.2.2) (pow_pos g.2.1 _))]
  have first := justAbove mono (show L n-1<L n by linarith) false true A D
  have last := justAbove (x:=1) (u:=L n) mono (show 0<L n-1 by linarith)
    true false (by linarith only [D]) (by linarith only [A])
  obtain ⟨a,ha,h,k⟩ := (Three.eventual_pos.and (first.and last)).exists
  have best := opt.2.2 (1+a) 1
  rw [len] at best
  have p := best (SP.series h k) (by linarith) zero_lt_one
  have w : (1:ℝ)<1+a := by linarith
  rw [ratio,max_eq_left w.le,min_eq_right w.le,div_one] at p
  exact w.trans_le p

theorem productLaw (n : ℕ) (g : Good t z) (i : ℕ) (h : i < 2*n+1) :
    (tab n t z true).k true i * (tab n t z true).k false i = t*(1-z)^2*z^n := by
  simp only [tab,if_pos (show 1<t ∧ 0<z ∧ z<1 from g)]
  rcases lt_trichotomy i n with p|p|p
  · simp [slope,p,c,w,W]
    have e := pow_add z (n-i) i
    rw [Nat.sub_add_cancel p.le] at e
    rw [e];ring
  · subst i;simp [slope,W];ring
  · simp [slope,p.ne',not_lt.mpr p.le,c,w,W]
    have e := pow_add z (n-(2*n-i)) (2*n-i)
    rw [Nat.sub_add_cancel (show 2*n-i ≤ n by omega)] at e
    rw [e];ring
end
end Diode.Dual
