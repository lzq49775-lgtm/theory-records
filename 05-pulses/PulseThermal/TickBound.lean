import PulseThermal.TickArithmetic

/-! Every test below bounds an entire interval. The min with the range
bound also handles panels that include a compactifying endpoint. -/
noncomputable section
namespace PulseThermal.Joint

def cubic (z : ℕ) := (z:ℝ) / (W:ℝ)^3

theorem fee_up {a b z : ℕ} {e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4*q a*q b*e ≤ cubic z) : e ≤ q (z/(4*a*b)+1) := by
  have hd : 0 < 4*a*b := by positivity
  have hq := div_le_div_of_nonneg_right (Dyadic.up (a := z) hd) Wreal.le
  apply le_trans _ hq
  unfold cubic q Dyadic.val at h
  unfold Dyadic.val
  push_cast
  have hh := Wreal
  rw [le_div_iff₀ hh,le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (pow_pos hh 3)] at h
  exact le_trans (le_of_eq (by field_simp [hh.ne']; ring :
    e * W * (4 * a * b) = 4*((a:ℝ)/W)*((b:ℝ)/W)*e*(W:ℝ)^3)) h

namespace Obs

def osc (o : Obs) (a b : ℕ) := o.top a-o.bottom b
def cost (o : Obs) (p : Bool) (a b : ℕ) :=
  if p then
    W*(b-a)*o.n*(hi a o.n-lo b o.n)+a*o.osc a b*(hi a o.m-lo b o.m)
  else
    o.top a*(b-a)*o.m*(hi a o.m-lo b o.m)
def fee (o : Obs) (p : Bool) (a b : ℕ) :=
  if a = 0 ∨ lo b o.m = 0 then o.osc a b
  else min (o.osc a b) (o.cost p a b/(4*a*lo b o.m)+1)

variable {o : Obs} {a b : ℕ} {t e : ℝ}

theorem sub_range {n : ℕ} (hab : a ≤ b) (hb : b ≤ W) (hn : n < 2^20) :
    lo b n ≤ hi a n ∧
    part n (q a)-part n (q b) ≤ q (hi a n)-q (lo b n) := by
  have hl := part_bounds hb hn
  have hr := part_bounds (hab.trans hb) hn
  exact ⟨qmono.mp ((hl.1.trans (part_anti n (qnn a) (qmono.mpr hab))).trans hr.2),
    sub_le_sub hr.2 hl.1⟩

theorem osc_eq (h : o.valid) (hab : a ≤ b) (hb : b ≤ W) :
    q (o.osc a b) = q (o.top a)-q (o.bottom b) := by
  apply qsub
  exact qmono.mp (((endpoint h hb).1.trans (anti h.1 (qnn _) (qmono.mpr hab) (qunit hb).2)).trans
    (endpoint h (hab.trans hb)).2)

theorem cost_eq (h : o.valid) (hab : a ≤ b) (hb : b ≤ W) :
    cubic (o.cost true a b) =
      (q b-q a)*o.n*(q (hi a o.n)-q (lo b o.n))+
        q a*(q (o.osc a b)*(q (hi a o.m)-q (lo b o.m))) ∧
    cubic (o.cost false a b) =
      q (o.top a)*(q b-q a)*o.m*(q (hi a o.m)-q (lo b o.m)) := by
  have hn := (sub_range hab hb h.2.1).1
  have hm := (sub_range hab hb h.2.2).1
  simp only [cubic,cost,if_true,Bool.false_eq_true,if_false,q,Dyadic.val,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_sub hm,Nat.cast_sub hab]
  have hw := Wreal
  constructor <;> field_simp [hw.ne'] <;> ring_nf
  simp

theorem fee_bound (h : o.valid) (_hab : a ≤ b) (hb : b ≤ W) {p : Bool}
    (hr : e ≤ q (o.osc a b)) (hc : 4*q a*part o.m (q b)*e ≤ cubic (o.cost p a b)) :
    e ≤ q (o.fee p a b) := by
  unfold fee
  split
  · exact hr
  next hh =>
    rcases le_total e 0 with he|he
    · exact he.trans (qnn _)
    have hpos := not_or.mp hh
    have hq : e ≤ q (o.cost p a b/(4*a*lo b o.m)+1) :=
      fee_up (Nat.pos_of_ne_zero hpos.1) (Nat.pos_of_ne_zero hpos.2)
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (part_bounds hb h.2.2).1
          (mul_nonneg (by norm_num) (qnn a))) he).trans hc)
    rcases le_total (o.osc a b) (o.cost p a b/(4*a*lo b o.m)+1) with h1|h1
    · rw [min_eq_left h1]; exact hr
    rw [min_eq_right h1]
    exact hq

theorem panel (h : o.valid) (hab : a ≤ b) (hb : b ≤ W) (ht : t ∈ UnitSeg) :
    let z := mix t (q a) (q b)
    o.response z ≤ mix t (q (o.top a)) (q (o.top b)) + q (o.fee true a b) ∧
    mix t (q (o.bottom a)) (q (o.bottom b)) ≤ o.response z + q (o.fee false a b) := by
  let f := o.response
  let z := mix t (q a) (q b)
  let v := mix t (f (q a)) (f (q b))
  have ha := hab.trans hb
  have he := between ht (qmono.mpr hab)
  have hz0 : q a ≤ z := he.1
  have hz1 : z ≤ q b := he.2
  have h0 := (qunit hb).2
  have hf := anti h.1 (qnn a) (qmono.mpr hab) h0
  have fa := endpoint h ha
  have fb := endpoint h hb
  have f1 : f z ≤ q (o.top a) :=
    (anti h.1 (qnn _) hz0 (hz1.trans h0)).trans fa.2
  have f2 : q (o.bottom b) ≤ f z :=
    fb.1.trans (anti h.1 ((qnn _).trans hz0) hz1 h0)
  have f3 : v ≤ q (o.top a) :=
    (mix_le ht fa.2 (hf.trans fa.2)).trans_eq (mix_constant _ _)
  have f4 : q (o.bottom b) ≤ v :=
    (mix_constant _ _).symm.trans_le (mix_le ht (fb.1.trans hf) fb.1)
  have hc := chord h.1 (qnn a) (qmono.mpr hab) h0 ht
  have hn := (sub_range hab hb h.2.1).2
  have hm := (sub_range hab hb h.2.2).2
  have ho : f (q a)-f (q b) ≤ q (o.osc a b) := by
    rw [osc_eq h hab hb]
    exact sub_le_sub fa.2 fb.1
  have hd := sub_nonneg.mpr (qmono.mpr hab)
  have hm0 := sub_nonneg.mpr (part_anti o.m (qnn a) (qmono.mpr hab))
  have left : f z - v ≤ q (o.fee true a b) := by
    apply fee_bound h hab hb
    · rw [osc_eq h hab hb]; exact sub_le_sub f1 f4
    rw [(cost_eq h hab hb).1]
    exact hc.1.trans (add_le_add (mul_le_mul_of_nonneg_left hn (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul ho hm hm0 (qnn _)) (qnn _)))
  have right : v - f z ≤ q (o.fee false a b) := by
    apply fee_bound h hab hb
    · rw [osc_eq h hab hb]; exact sub_le_sub f3 f2
    rw [(cost_eq h hab hb).2,← neg_sub]
    exact hc.2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right fa.2 hd) (Nat.cast_nonneg _)) hm hm0
      (mul_nonneg (mul_nonneg (qnn _) hd) (Nat.cast_nonneg _)))
  constructor
  · exact (sub_le_iff_le_add'.mp left).trans (add_le_add (mix_le ht fa.2 fb.2) le_rfl)
  exact (mix_le ht fa.1 fb.1).trans (sub_le_iff_le_add'.mp right)

end Obs
end PulseThermal.Joint
