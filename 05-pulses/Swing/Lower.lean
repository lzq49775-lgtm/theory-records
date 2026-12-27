import Swing.Recovery
import PulseThermal.ClockLower

/-! Integer lower witnesses at three physical sites. The first spectrum
has two masses m,n at a/S,b/S and the second has mass w at c/S.
The weights need not sum to the same quantity. -/
noncomputable section
open Set
namespace PulseThermal.Swing
open Clock (S val pos vn site)

structure Witness where
  a : ℕ
  b : ℕ
  c : ℕ
  m : ℕ
  n : ℕ
  w : ℕ

def den (a : ℕ) : ℕ := S^10 + a^10
def dif (k a : ℕ) := S^k - a^k
def near (x y e : ℕ) : Prop :=
  S*x ≤ S*y + e*(x+y) ∧ S*y ≤ S*x + e*(x+y)
def separated (x y r : ℕ) : Prop :=
  S*y+r*(x+y) ≤ S*x ∨ S*x+r*(x+y) ≤ S*y

def Witness.test (t : Witness) (i j e r : ℕ) : Prop :=
  site t.a ∧ site t.b ∧ site t.c ∧ 0 < t.m ∧ 0 < t.w ∧
  near (t.m*dif i t.a + t.n*dif i t.b) (t.w*dif i t.c) e ∧
  near (t.m*dif j t.a + t.n*dif j t.b) (t.w*dif j t.c) e ∧
  separated ((t.m*dif 10 t.a*den t.b+t.n*dif 10 t.b*den t.a)*den t.c)
    (t.w*dif 10 t.c*den t.a*den t.b) r

instance (t : Witness) (i j e r : ℕ) : Decidable (t.test i j e r) := by
  unfold Witness.test Clock.site near separated
  infer_instance

variable {a b c i j k x y e r : ℕ}

theorem tick_rat (ha : site a) (k : ℕ) : tick k (val a) = dif k a/(S:ℝ)^k := by
  have hS := pos
  rw [tick,val,dif,div_pow,Nat.cast_sub (Nat.pow_le_pow_left ha.2.le _)]
  push_cast
  field_simp

theorem den_pos (a : ℕ) : (0:ℝ) < den a := by
  have hS := pos
  rw [den]
  push_cast
  positivity

theorem wave_rat (ha : site a) : wave (val a) = (dif 10 a:ℝ)/den a := by
  have hS := pos
  have h : 0 < 1 + (val a)^10 := by have := ha.open.1; positivity
  rw [wave,show 1-val a^10=tick 10 (val a) from rfl,tick_rat ha,val,div_pow]
  rw [den]
  push_cast
  field_simp

theorem near.overlap {u v D : ℝ} (hd : 0 < D) (hu : u*D = x) (hv : v*D = y)
    (h : near x y e) : ∃ p, close (val e) u p ∧ close (val e) v p := by
  have h1 : (S:ℝ)*x ≤ S*y + e*((x:ℝ)+y) := by exact_mod_cast h.1
  have h2 : (S:ℝ)*y ≤ S*x + e*((x:ℝ)+y) := by exact_mod_cast h.2
  rw [← hu,← hv] at h1 h2
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_left (hu.symm ▸ Nat.cast_nonneg x) hd
  have hv0 : 0 ≤ v := nonneg_of_mul_nonneg_left (hv.symm ▸ Nat.cast_nonneg y) hd
  apply Swing.overlap (vn e) hu0 hv0
  · apply le_of_mul_le_mul_left _ pos
    unfold val
    field_simp [pos.ne']
    apply le_of_mul_le_mul_right _ hd
    linarith only [h1,h2]
  · apply le_of_mul_le_mul_left _ pos
    unfold val
    field_simp [pos.ne']
    apply le_of_mul_le_mul_right _ hd
    linarith only [h1,h2]

theorem separated.lower {A B : Net} {u v D : ℝ} (ha : fits i j (val e) u v A)
    (hb : fits i j (val e) u v B) (hd : 0 < D)
    (hA : response A wave * D = x) (hB : response B wave * D = y)
    (h : separated x y r) : val r ≤ risk i j (val e) := by
  have aux {X Y : Net} {m n : ℕ} (hx : fits i j (val e) u v X)
      (hy : fits i j (val e) u v Y) (hX : response X wave * D = m)
      (hY : response Y wave * D = n) (he : S*n+r*(m+n) ≤ S*m) : val r ≤ risk i j (val e) := by
    apply le_trans _ (risk.bound hx hy)
    have ht : (S:ℝ)*n+r*((m:ℝ)+n) ≤ S*m := by exact_mod_cast he
    rw [← hX,← hY] at ht
    rw [val,div_le_div_iff₀ pos (add_pos hx.1 hy.1)]
    apply le_of_mul_le_mul_right _ hd
    linarith only [ht]
  rcases h with h|h
  · exact aux ha hb hA hB h
  · rw [Nat.add_comm x y] at h
    exact aux hb ha hB hA h

set_option maxHeartbeats 1200000 in
theorem witness (t : Witness) (h : t.test i j e r) : val r ≤ risk i j (val e) := by
  obtain ⟨ha,hb,hc,hm,hw,hi,hj,hr⟩ := h
  let A := single (val t.a) t.m ha.open (Nat.cast_nonneg _) ++
           single (val t.b) t.n hb.open (Nat.cast_nonneg _)
  let B := single (val t.c) t.w hc.open (Nat.cast_nonneg _)
  have hp : 0 < response A wave := by
    simp only [A,response_append,response_single]
    exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast hm) (wave_pos ha.open))
      (mul_nonneg (Nat.cast_nonneg _) (wave_pos hb.open).le)
  have hq : 0 < response B wave := by
    simp only [B,response_single]
    exact mul_pos (by exact_mod_cast hw) (wave_pos hc.open)
  have hS := pos
  have obs (k : ℕ) (h : near (t.m*dif k t.a+t.n*dif k t.b) (t.w*dif k t.c) e) :
      ∃ x, close (val e) (response A (tick k)) x ∧ close (val e) (response B (tick k)) x := by
    apply near.overlap (pow_pos hS k) _ _ h
    · simp only [A,response_append,response_single,tick_rat ha,tick_rat hb]
      push_cast
      field_simp
    · simp only [B,response_single,tick_rat hc]
      push_cast
      field_simp
  obtain ⟨u,ux,uy⟩ := obs i hi
  obtain ⟨v,vx,vy⟩ := obs j hj
  have d1 := den_pos t.a
  have d2 := den_pos t.b
  have d3 := den_pos t.c
  apply separated.lower (A:=A) (B:=B) (u:=u) (v:=v) ⟨hp,ux,vx⟩ ⟨hq,uy,vy⟩
    (mul_pos (mul_pos d1 d2) d3) _ _ hr
  · simp only [A,response_append,response_single,wave_rat ha,wave_rat hb]
    push_cast
    field_simp
    ring
  · simp only [B,response_single,wave_rat hc]
    push_cast
    field_simp
    ring

end PulseThermal.Swing
