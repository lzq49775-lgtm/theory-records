import PulseThermal.PulseChord
import PulseThermal.Dyadic

/-! Directed fixed-point arithmetic for the joint observations. -/
noncomputable section
namespace PulseThermal.Joint
open Dyadic

def W : ℕ := 10^36
def q (k : ℕ) := val k W

theorem Wpos : 0 < W := by norm_num [W]
theorem Wreal : 0 < (W:ℝ) := by exact_mod_cast Wpos
theorem qmono {a b : ℕ} : q a ≤ q b ↔ a ≤ b := val_le Wpos
theorem qstrict {a b : ℕ} : q a < q b ↔ a < b := lt_iff_lt_of_le_iff_le qmono
theorem qpos {k : ℕ} (h : 0 < k) : 0 < q k :=
  div_pos (by exact_mod_cast h : (0:ℝ) < k) Wreal
theorem qnn (k : ℕ) : 0 ≤ q k := val_nonneg _ _
theorem qW : q W = 1 := div_self Wreal.ne'
theorem qzero : q 0 = 0 := by simp [q,val]
theorem qadd (a b : ℕ) : q (a+b) = q a + q b := by simp [q,val,add_div]
theorem qsub {a b : ℕ} (h : b ≤ a) : q (a-b) = q a - q b := by
  simp [q,val,Nat.cast_sub h,sub_div]
theorem qmul (a b : ℕ) : q (a*b) = (a:ℝ)*q b := by simp [q,val,mul_div_assoc]
theorem qunit {k : ℕ} (hk : k ≤ W) : q k ∈ UnitSeg :=
  ⟨qnn _,(qmono.mpr hk).trans_eq qW⟩

theorem div_down (a : ℕ) {b : ℕ} (hb : 0 < b) : q (a*W/b) ≤ val a b := by
  have h := div_le_div_of_nonneg_right (down (a := a*W) hb) Wreal.le
  unfold val at h
  rw [Nat.cast_mul,mul_div_right_comm,mul_div_cancel_right₀ _ Wreal.ne'] at h
  exact h

theorem div_up (a : ℕ) {b : ℕ} (hb : 0 < b) : val a b ≤ q (a*W/b+1) := by
  have h := div_le_div_of_nonneg_right (up (a := a*W) hb) Wreal.le
  unfold val at h
  rw [Nat.cast_mul,mul_div_right_comm,mul_div_cancel_right₀ _ Wreal.ne'] at h
  exact h

theorem div_id (a b : ℕ) : val a b = q a/q b := by
  unfold q val
  rw [div_div_div_cancel_right₀ Wreal.ne']

def bitFactor (x n : ℕ) : ℕ := if n%2=1 then x else W
def ap (pad x : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => W
  | k+1,n => if n=0 then W else
    Nat.add (Nat.div (Nat.mul (Nat.pow (ap pad x k (n/2)) 2) (bitFactor x n)) (W*W)) pad

theorem round_mul (z y : ℕ) :
    q (z^2*y/(W*W)) ≤ (q z)^2 * q y ∧
    (q z)^2 * q y ≤ q (z^2*y/(W*W)+1) := by
  have h := Nat.mul_pos Wpos Wpos
  have hl := div_le_div_of_nonneg_right (down (a:=z^2*y) h) Wreal.le
  have hu := div_le_div_of_nonneg_right (up (a:=z^2*y) h) Wreal.le
  have he : val (z^2*y) (W*W) / W = (q z)^2*q y := by
    unfold q val
    push_cast
    rw [div_pow,div_mul_div_comm,div_div,pow_two (W:ℝ)]
  exact ⟨hl.trans_eq he,he.symm.trans_le hu⟩

theorem ap_bounds (x n k : ℕ) (hn : n < 2^k) :
    q (ap 0 x k n) ≤ (q x)^n ∧ (q x)^n ≤ q (ap 1 x k n) := by
  induction k generalizing n with
  | zero =>
    have hz : n=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
    simp [hz,ap,qW]
  | succ k ih =>
    by_cases hz : n=0
    · simp [hz,ap,qW]
    have he : (q x)^n=((q x)^(n/2))^2*q (bitFactor x n) := by
      have e : q (bitFactor x n) = (q x)^(n%2) := by
        rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [bitFactor,h,qW]
      rw [e,← pow_mul,← pow_add,Nat.div_add_mod' n 2]
    have hl := ih (n/2) (by rw [pow_succ] at hn; omega)
    rw [he, ap,ap,if_neg hz,if_neg hz]
    change q ((ap 0 x k (n/2))^2 * bitFactor x n/(W*W)) ≤ _ ∧
      _ ≤ q ((ap 1 x k (n/2))^2 * bitFactor x n/(W*W)+1)
    exact ⟨(round_mul _ _).1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (qnn _) hl.1 2) (qnn _)),
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (pow_nonneg (qnn _) _) hl.2 2) (qnn _)).trans (round_mul _ _).2⟩

def lo (x n : ℕ) := if n=0 then W else W-ap 1 x 20 n
def hi (x n : ℕ) := if n=0 then W else W-ap 0 x 20 n

theorem part_bounds {x n : ℕ} (hx : x ≤ W) (hn : n < 2^20) :
    q (lo x n) ≤ part n (q x) ∧ part n (q x) ≤ q (hi x n) := by
  by_cases hz : n=0
  · simp [lo,hi,part,hz,qW]
  have h := ap_bounds x n 20 hn
  have hr : ap 0 x 20 n ≤ W :=
    qmono.mp ((h.1.trans (pow_le_one₀ (qnn _) (qunit hx).2)).trans_eq qW.symm)
  simp only [lo,hi,part,if_neg hz,qsub hr,qW]
  refine ⟨?_,sub_le_sub_left h.1 _⟩
  rcases le_total (ap 1 x 20 n) W with ha|ha
  · rw [qsub ha,qW]
    exact sub_le_sub_left h.2 _
  rw [Nat.sub_eq_zero_of_le ha,qzero]
  exact sub_nonneg.mpr (pow_le_one₀ (qnn _) (qunit hx).2)

namespace Obs

def valid (o : Obs) : Prop := o.regular ∧ o.n < 2^20 ∧ o.m < 2^20
instance (o : Obs) : Decidable o.valid := by unfold valid regular; infer_instance

/-- The denominator at the very slow endpoint vanishes for a pulse train.
The limiting response there is the duty. -/
def bottom (o : Obs) (x : ℕ) :=
  if x = W then o.n*W/o.m else lo x o.n*W/hi x o.m

def top (o : Obs) (x : ℕ) :=
  if x = W then (if o.m=0 then 0 else o.n*W/o.m+1)
  else if lo x o.m=0 then W else hi x o.n*W/lo x o.m+1

variable {o : Obs} {x : ℕ}

theorem endpoint (h : o.valid) (hx : x ≤ W) :
    q (o.bottom x) ≤ o.response (q x) ∧ o.response (q x) ≤ q (o.top x) := by
  rcases hx.eq_or_lt with hh|hh
  · subst x
    rw [qW]
    by_cases hm : o.m=0
    · simp [bottom,top,response,hm,part,h.1.1.ne',qzero]
    simp only [bottom,top,response,if_pos rfl,if_neg hm,one_pow,kernel_one]
    exact ⟨div_down _ (Nat.pos_of_ne_zero hm),div_up _ (Nat.pos_of_ne_zero hm)⟩
  have hd : 0 < part o.m (q x) := by
    unfold part
    split
    · exact zero_lt_one
    next hm => exact sub_pos.mpr (pow_lt_one₀ (qnn _) ((qstrict.mpr hh).trans_eq qW) hm)
  have hl := part_bounds hx h.2.1
  have hm := part_bounds hx h.2.2
  have hp : 0 < hi x o.m := qstrict.mp (qzero.trans_lt (hd.trans_le hm.2))
  have hn := nonneg h.1 (qunit hx)
  have hid := identity h.1 (qunit hx)
  simp only [bottom,top,if_neg hh.ne]
  constructor
  · apply (div_down _ hp).trans
    rw [div_id,div_le_iff₀ (qpos hp)]
    exact (hl.1.trans_eq hid.symm).trans (mul_le_mul_of_nonneg_left hm.2 hn)
  split
  · rw [qW]
    have ht := anti h.1 (show 0 ≤ (0:ℝ) from le_rfl) (qnn x) (qunit hx).2
    apply ht.trans
    have hz : o.response 0 = 1 := by
      unfold response
      split
      · simp [part,h.1.1.ne']
      next h0 => rw [zero_pow h0,kernel_zero (duty h.1 h0).1]
    exact hz.le
  next h0 =>
    have hp' := Nat.pos_of_ne_zero h0
    apply le_trans _ (div_up _ hp')
    rw [div_id,le_div_iff₀ (qpos hp')]
    exact ((mul_le_mul_of_nonneg_left hm.1 hn).trans_eq hid).trans hl.2

end Obs
end PulseThermal.Joint
