import PulseThermal.GridCertificate
import PulseThermal.ClockError

/-! Explicit allowances for short decimal tables. The timing, three
coefficients and printed error ceiling are checked against a certified row. -/

noncomputable section
open Set
namespace PulseThermal
open ClockError
def AffineBound (d p A B C U : ℝ) :=
  ∀ μ : Law, |μ.peak d - (A + B*μ.step p - C*μ.step 1)| ≤ U

namespace Grid
open Timing
variable {z : Row}

structure Printed where
  first : ℕ
  dc : ℕ
  early : ℕ
  last : ℕ
  bound : ℕ

def p12 (k : ℕ) := k * (3*10^68)
def c10 (k : ℕ) := k * (3*10^70)
def u9 (k : ℕ) := k * (3*10^71)
def ptol := 15*10^67
def ctol := 15*10^69
def utol := 15*10^70
def floorP := 27*10^76
def close (a b t : ℕ) := a ≤ b+t ∧ b ≤ a+t

def fitsPrint (z : Row) (w : Printed) : Prop :=
  floorP ≤ z.p ∧ floorP ≤ p12 w.first ∧ p12 w.first < S ∧
  c10 w.early ≤ S ∧ 0 < c10 w.last ∧
  close z.p (p12 w.first) ptol ∧ close (z.d+z.e) (c10 w.dc) ctol ∧
  close z.c (c10 w.early) ctol ∧ close (z.d+z.c) (S+c10 w.last) ctol ∧
  z.eHi + utol ≤ u9 w.bound

instance (z : Row) (w : Printed) : Decidable (fitsPrint z w) := by
  unfold fitsPrint close
  infer_instance

theorem close_sound {a b t : ℕ} (h : close a b t) : |v a-v b| ≤ v t := by
  have h1 := mono.mpr h.1
  have h2 := mono.mpr h.2
  rw [add] at h1 h2
  rw [abs_le]
  constructor <;> linarith only [h1,h2]

theorem time_print {p q : ℕ} (hp : floorP ≤ p) (hq : floorP ≤ q) (h : close p q ptol)
    (μ : Law) : |μ.step (v p)-μ.step (v q)| ≤ 0.0000000003 := by
  have h0 : v floorP = 0.0009 := by norm_num [v,Dyadic.val,S,floorP]
  have ht := close_sound h
  rw [show v ptol = 0.0000000000005 by norm_num [v,Dyadic.val,S,ptol]] at ht
  have hmin : 0.0009 ≤ min (v p) (v q) := by rw [← h0]; exact le_min (mono.mpr hp) (mono.mpr hq)
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hm := mul_le_mul he hmin (by norm_num) (Real.exp_pos _).le
  have hs : 0 < min (v p) (v q) := lt_of_lt_of_le (by norm_num) hmin
  refine (step_diff μ (lt_min_iff.mp hs).1 (lt_min_iff.mp hs).2).trans ?_
  rw [stepCost,div_le_iff₀ (mul_pos (Real.exp_pos _) hs)]
  linarith only [ht,hm]

theorem rounded {p q d e c A B C U : ℝ} (hp : 0 < p) (hb : B ∈ UnitSeg)
    (ha : |d+e-A| ≤ 0.00000000005) (hb' : |c-B| ≤ 0.00000000005)
    (hc : |d+c-(1+C)| ≤ 0.00000000005)
    (ht : ∀ μ : Law, |μ.step p-μ.step q| ≤ 0.0000000003)
    (hu : ∀ μ : Law, |μ.peak d-rule d c e μ.mean (μ.moment p)| ≤ U) :
    AffineBound d q A B C (U+0.0000000005) := by
  intro μ
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb'
  have h3 := abs_le.mp hc
  have h4 := abs_le.mp (ht μ)
  have h5 := abs_le.mp (hu μ)
  have X := step_mem μ hp.le
  have Y := step_mem μ zero_le_one
  have he : rule d c e μ.mean (μ.moment p) =
      d+e + c*μ.step p - (d+c-1)*μ.step 1 := by
    rw [Law.step_one,Law.step_eq,rule]
    ring
  rw [he] at h5
  have small {x y ε : ℝ} (hx : x ∈ UnitSeg) (hy : -ε ≤ y ∧ y ≤ ε) (hz : 0 ≤ ε) :
      -ε ≤ y*x ∧ y*x ≤ ε := by
    exact ⟨by linarith only [mul_le_mul_of_nonneg_right hy.1 hx.1,mul_le_mul_of_nonneg_left hx.2 hz],
      (mul_le_mul_of_nonneg_right hy.2 hx.1).trans (mul_le_of_le_one_right hz hx.2)⟩
  have i := small X h2 (by norm_num)
  have j := small Y h3 (by norm_num)
  have k := small hb h4 (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,i.1,i.2,j.1,j.2,k.1,k.2,h5.1,h5.2]

def Printed.certified (d : ℝ) (w : Printed) :=
  v (p12 w.first) ∈ OpenUnit ∧ 0 < v (c10 w.last) ∧
  AffineBound d (v (p12 w.first)) (v (c10 w.dc)) (v (c10 w.early)) (v (c10 w.last)) (v (u9 w.bound))

theorem print_sound {w : Printed} (h : z.Certified) (hw : fitsPrint z w) :
    w.certified (v z.d) := by
  obtain ⟨pf,qf,qu,b1,c1,ht,ha,hb,hc,hu⟩ := hw
  have ha' := close_sound ha
  have hb' := close_sound hb
  have hc' := close_sound hc
  have he := mono.mpr hu
  have hq := unit (lt_of_lt_of_le (by norm_num [floorP]) qf) qu
  rw [add,show v utol = 0.0000000005 by norm_num [v,Dyadic.val,S,utol]] at he
  have hf : v ctol = 0.00000000005 := by norm_num [v,Dyadic.val,S,ctol]
  rw [add,hf] at ha'
  rw [hf] at hb'
  rw [add,add,base,hf] at hc'
  refine ⟨hq,pos c1,fun μ => ?_⟩
  exact le_trans (rounded h.2.1.1 ⟨nn _,(mono.mpr b1).trans_eq base⟩
    ha' hb' hc' (time_print pf qf ht) h.2.2.1 μ) he

end Grid
end PulseThermal
