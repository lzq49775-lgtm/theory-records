import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
Sauter surrogate for common-exposure D² evaporation, finite populations.
x denotes D32/d at injection, w the INITIAL LIQUID MASS fractions.
Real.sqrt is zero on the negative half-line (extinguished droplets).
No distribution family, fitted parameters, or positive lower mass cutoff.
-/
noncomputable section
open Finset
namespace Spray

def core (z : ℝ) := Real.sqrt z ^ 3

def stop : ℝ := 3 + 2 * Real.sqrt 3

theorem stop_pos : 0 < stop := by unfold stop; positivity

/-- A global supporting line, valid even on the dry side. -/
lemma support (z r : ℝ) (hr : 0 ≤ r) :
    3 * r * z - r ^ 3 ≤ 2 * core z := by
  unfold core
  by_cases hz : 0 ≤ z
  · have h := mul_nonneg (sq_nonneg (Real.sqrt z - r))
      (show 0 ≤ 2 * Real.sqrt z + r by positivity)
    nlinarith only [h, congrArg (fun v : ℝ => r * v) (Real.sq_sqrt hz)]
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_ge hz), pow_nonneg hr 3]

lemma support_eq (z : ℝ) :
    3 * Real.sqrt z * z - Real.sqrt z ^ 3 = 2 * core z := by
  unfold core
  by_cases hz : 0 ≤ z
  · linear_combination -3 * Real.sqrt z * Real.sq_sqrt hz
  · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hz)]

/-- Continuous extension of (core(1+s*a) - 1)/s through s=0.
    The denominator max 1 (-s*a) accounts for clipping after extinction. -/
def slope (a s : ℝ) : ℝ :=
  let r := Real.sqrt (1 + s*a)
  a * (r^2 + r + 1) / ((r+1) * max 1 (-(s*a)))

lemma slope_zero (a : ℝ) : slope a 0 = 3*a/2 := by
  norm_num [slope]
  ring

lemma slope_cont (a : ℝ) : Continuous (slope a) := by
  unfold slope
  dsimp
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro x
    have hh : 0 < max 1 (-(x*a)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity

lemma slope_ident (a s : ℝ) :
    s * slope a s = core (1+s*a) - 1 := by
  unfold slope core
  dsimp
  by_cases hz : 0 ≤ 1+s*a
  · rw [max_eq_left (by linarith : -(s*a) ≤ 1), mul_one, ← mul_div_assoc]
    apply (div_eq_iff (by positivity : Real.sqrt (1+s*a)+1 ≠ 0)).2
    linear_combination -(Real.sqrt (1+s*a)^2 + Real.sqrt (1+s*a) + 1) *
      Real.sq_sqrt hz
  · rw [max_eq_right (by linarith : 1 ≤ -(s*a)),
        Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hz), ← mul_div_assoc]
    apply (div_eq_iff (mul_ne_zero (show (0:ℝ)+1 ≠ 0 by norm_num) (show -(s*a) ≠ 0 by linarith))).2
    ring

/-- Strict increase of the secant even if the smaller droplets have vanished. -/
lemma slope_strict {a s t : ℝ} (ha : a ≠ 0) (hs : 0 ≤ s) (hst : s < t) :
    slope a s < slope a t := by
  have ht : 0 < t := lt_of_le_of_lt hs hst
  rcases hs.eq_or_lt with h | h
  · subst s
    rw [slope_zero]
    apply lt_of_mul_lt_mul_left _ ht.le
    rw [slope_ident]
    set z := 1+t*a
    have hn : Real.sqrt z ≠ 1 := by
      rw [Ne, Real.sqrt_eq_one]
      exact fun he => mul_ne_zero ht.ne' ha (by unfold z at he; linarith)
    have hh := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (show 0 < 2 * Real.sqrt z + 1 by positivity)
    have hl : z ≤ Real.sqrt z ^ 2 := by
      rcases le_total 0 z with hz | hz
      · exact (Real.sq_sqrt hz).ge
      · exact hz.trans (sq_nonneg _)
    unfold core
    have hz : z = 1+t*a := rfl
    nlinarith only [hh, hl, hz]
  · set r := Real.sqrt (1+s*a)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hn : r ≠ 1 := by
      unfold r
      rw [Ne, Real.sqrt_eq_one]
      exact fun he => mul_ne_zero h.ne' ha (by linarith)
    have hgap : 3*r-r^3 < 2 := by
      nlinarith only [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
        (show 0 < r+2 by positivity)]
    have h1 : 3*r*(1+s*a)-r^3 = 2*(s*slope a s + 1) := by
      rw [slope_ident, sub_add_cancel]
      exact support_eq _
    have h2 : 3*r*(1+t*a)-r^3 ≤ 2*(t*slope a t + 1) := by
      rw [slope_ident, sub_add_cancel]
      exact support _ _ hr
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*s*t by positivity)
    have hdiff : 0 < t-s := sub_pos.mpr hst
    linear_combination s * h2 - t * h1 + (t-s) * hgap

/-- The sharp endpoint certificate. The bound holds pointwise except
    for equality at x=1 (the monodisperse case) or the excluded x=0. -/
theorem endpoint {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) :
    1 + 3*stop*(1-x) < core (1+stop*(1-x^2)) := by
  set q := Real.sqrt 3
  have hq : q^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < q := by unfold q; positivity
  have hr : stop = 3 + 2*q := rfl
  have hs := stop_pos
  by_cases h : 0 ≤ 1+q*(1-x)
  · have h1 := support (1+stop*(1-x^2)) (1+q*(1-x)) h
    have h2 : 3*(1+q*(1-x))*(1+stop*(1-x^2)) - (1+q*(1-x))^3 =
        2*(1 + 3*stop*(1-x)) + 6*stop*x*(x-1)^2 := by
      rw [hr]
      linear_combination (x-1)^2 * (q*(x-1) + 6*x + 3) * hq
    have h3 := mul_pos (show 0 < 6*stop*x by positivity)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith only [h1,h2,h3]
  · have hx1 : 1 < x := by
      apply lt_of_not_ge
      intro hxle
      exact h (add_nonneg zero_le_one (mul_nonneg hp.le (sub_nonneg.mpr hxle)))
    have hl : 1 + 3*stop*(1-x) < 0 := by
      rw [hr]
      nlinarith
    exact hl.trans_le (by unfold core; positivity)

/-- Every finite distribution is represented by its positive-mass bins. -/
structure Cloud (ι : Type*) [Fintype ι] where
  w : ι → ℝ
  x : ι → ℝ
  wp : ∀ i, 0 < w i
  xp : ∀ i, 0 < x i
  mass : ∑ i, w i = 1
  sauter : ∑ i, w i * x i = 1
  poly : ∃ i, x i ≠ 1

/-- Single-diameter defect after subtracting the tangent at x=1. -/
def gap (x s : ℝ) := slope (1-x^2) s - 3*(1-x)

lemma gap_zero (s : ℝ) : gap 1 s = 0 := by simp [gap, slope]

lemma gap_strict {x s t : ℝ} (hx : 0 < x) (hne : x ≠ 1)
    (hs : 0 ≤ s) (hst : s < t) : gap x s < gap x t := by
  have ha : 1-x^2 ≠ 0 := by
    intro he
    apply hne
    nlinarith [mul_pos (show 0 < x+1 by positivity)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)), congrArg (fun v : ℝ => v*(x-1)) he]
  exact sub_lt_sub_right (slope_strict ha hs hst) _

lemma gap_start {x : ℝ} (hne : x ≠ 1) : gap x 0 < 0 := by
  unfold gap
  rw [slope_zero]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

lemma gap_stop {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : 0 < gap x stop := by
  apply lt_of_mul_lt_mul_left _ stop_pos.le
  unfold gap
  rw [mul_sub, slope_ident]
  linarith [endpoint hx hne]

variable {ι : Type*} [Fintype ι]

def bias (p : Cloud ι) (s : ℝ) := ∑ i, p.w i * gap (p.x i) s

lemma bias_cont (p : Cloud ι) : Continuous (bias p) := by
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul ((slope_cont _).sub continuous_const)

lemma weighted_strict (p : Cloud ι) (f g : ℝ → ℝ)
    (h1 : f 1 = g 1) (hlt : ∀ x, 0 < x → x ≠ 1 → f x < g x) :
    ∑ i, p.w i * f (p.x i) < ∑ i, p.w i * g (p.x i) := by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hx : p.x i = 1
    · rw [hx, h1]
    · exact (mul_lt_mul_of_pos_left (hlt _ (p.xp i) hx) (p.wp i)).le
  · obtain ⟨i, hi⟩ := p.poly
    exact ⟨i, mem_univ _, mul_lt_mul_of_pos_left (hlt _ (p.xp i) hi) (p.wp i)⟩

lemma bias_strict (p : Cloud ι) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    bias p s < bias p t :=
  weighted_strict p (fun x => gap x s) (fun x => gap x t)
    (by simp [gap_zero]) (fun _ hx hn => gap_strict hx hn hs hst)

theorem bias_root (p : Cloud ι) :
    ∃ r ∈ Set.Ioo (0:ℝ) stop, bias p r = 0 := by
  have ha : bias p 0 < 0 := by
    simpa only [bias, mul_zero, sum_const_zero] using
      weighted_strict p (fun x => gap x 0) (fun _ => 0)
        (gap_zero _) (fun _ _ hn => gap_start hn)
  have hb : 0 < bias p stop := by
    simpa only [bias, mul_zero, sum_const_zero] using
      weighted_strict p (fun _ => 0) (fun x => gap x stop)
        (gap_zero _).symm (fun _ hx hn => gap_stop hx hn)
  exact intermediate_value_Ioo stop_pos.le (bias_cont p).continuousOn ⟨ha, hb⟩

/-- Nondimensional exposure t = integral(K dt_phys) / D32_initial². -/
def liquid (p : Cloud ι) (t : ℝ) := ∑ i, p.w i * core (1-t*p.x i^2)
def mono (t : ℝ) := core (1-t)
def odds (t : ℝ) := t / (1-t)
def timeOf (s : ℝ) := s / (1+s)
def cutoff : ℝ := Real.sqrt 3 / 2

lemma timeOf_stop : timeOf stop = cutoff := by
  unfold timeOf cutoff
  apply (div_eq_iff (show 1+stop ≠ 0 by have := stop_pos; positivity)).mpr
  unfold stop
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma cutoff_lt : cutoff < 1 := by
  unfold cutoff
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma time_pos {s : ℝ} (hs : 0 < s) : 0 < timeOf s := by
  unfold timeOf
  positivity

lemma time_mono {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    timeOf u < timeOf v ↔ u < v := by
  unfold timeOf
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

lemma odds_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 0 < odds t :=
  div_pos ht (sub_pos.mpr ht1)

lemma odds_timeOf {s : ℝ} (hs : 0 ≤ s) : odds (timeOf s) = s := by
  unfold odds timeOf
  have h : 1+s ≠ 0 := by positivity
  rw [show 1-s/(1+s) = 1/(1+s) by field_simp]
  field_simp

lemma odds_mono {u v : ℝ} (hu : u < 1) (hv : v < 1) :
    odds u < odds v ↔ u < v := by
  unfold odds
  rw [div_lt_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hv)]
  constructor <;> intro h <;> linarith

lemma scale_core (x t : ℝ) (ht : t < 1) :
    core (1-t*x^2) = mono t * core (1+odds t*(1-x^2)) := by
  have hd : 0 < 1-t := sub_pos.mpr ht
  have h : 1-t*x^2 = (1-t)*(1+odds t*(1-x^2)) := by
    unfold odds
    field_simp
    ring
  unfold mono core
  rw [h, Real.sqrt_mul hd.le, mul_pow]

lemma mono_pos {t : ℝ} (ht : t < 1) : 0 < mono t := by
  exact pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr ht)) _

/-- Exact relation to the physical observable, without division by the bias. -/
theorem mass_difference (p : Cloud ι) {t : ℝ} (ht : t < 1) :
    liquid p t - mono t = mono t * odds t * bias p (odds t) := by
  have hbin (i : ι) : p.w i * core (1-t*p.x i^2) =
      mono t * odds t * (p.w i * gap (p.x i) (odds t)) +
      (mono t * (1+3*odds t)) * p.w i -
      (mono t * (3*odds t)) * (p.w i * p.x i) := by
    rw [scale_core _ _ ht]
    unfold gap
    linear_combination -mono t * p.w i * slope_ident (1-p.x i^2) (odds t)
  unfold liquid bias
  simp_rw [hbin]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    p.mass, p.sauter]
  ring

/-- Exactly one sign reversal before the surrogate disappears.
    The strict inequalities exclude every other equality in (0,1). -/
theorem single_crossing (p : Cloud ι) :
    ∃ c ∈ Set.Ioo (0:ℝ) cutoff, liquid p c = mono c ∧
      (∀ t, 0 < t → t < c → liquid p t < mono t) ∧
      (∀ t, c < t → t < 1 → mono t < liquid p t) := by
  obtain ⟨r, ⟨hr,hrs⟩, he⟩ := bias_root p
  have hc : timeOf r < cutoff := by
    rw [← timeOf_stop]
    exact (time_mono hr.le stop_pos.le).mpr hrs
  have hc1 := hc.trans cutoff_lt
  refine ⟨timeOf r, ⟨time_pos hr,hc⟩, ?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [mass_difference p hc1, odds_timeOf hr.le, he, mul_zero]
  · intro t ht htc
    have ht1 := htc.trans hc1
    have hp := odds_pos ht ht1
    have hlt := (odds_mono ht1 hc1).mpr htc
    rw [odds_timeOf hr.le] at hlt
    have hn := bias_strict p hp.le hlt
    rw [he] at hn
    apply sub_neg.mp
    rw [mass_difference p ht1]
    exact mul_neg_of_pos_of_neg (mul_pos (mono_pos ht1) hp) hn
  · intro t hct ht1
    have hp := odds_pos ((time_pos hr).trans hct) ht1
    have hlt := (odds_mono hc1 ht1).mpr hct
    rw [odds_timeOf hr.le] at hlt
    have hn := bias_strict p hr.le hlt
    rw [he] at hn
    apply sub_pos.mp
    rw [mass_difference p ht1]
    exact mul_pos (mul_pos (mono_pos ht1) hp) hn

#print axioms single_crossing

/-! Sharpness. Every time strictly inside the claimed range is realized
by a cloud of just two sizes, both finite and both of positive mass. -/

def shape (s x : ℝ) :=
  let a := 1-x^2
  let r := Real.sqrt (1+s*a)
  (1+x) * (r^2+r+1) / ((r+1) * max 1 (-(s*a)))

lemma shape_cont (s : ℝ) : Continuous (shape s) := by
  unfold shape
  dsimp
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro x
    have hp : 0 < max 1 (-(s*(1-x^2))) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity

lemma gap_shape (x s : ℝ) : gap x s = (1-x) * (shape s x - 3) := by
  unfold gap slope shape
  dsimp
  ring

lemma shape_one (s : ℝ) : shape s 1 = 3 := by norm_num [shape]

lemma shape_zero (s : ℝ) : shape s 0 = slope 1 s := by simp [shape, slope]

lemma shape_stop : shape stop 0 = 3 := by
  have hq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt (1 + stop*1) = 1+Real.sqrt 3 := by
    apply (Real.sqrt_eq_iff_eq_sq (by have := stop_pos; positivity)
      (by positivity)).2
    unfold stop
    nlinarith
  rw [shape_zero]
  apply mul_left_cancel₀ stop_pos.ne'
  rw [slope_ident]
  unfold core
  rw [hr]
  unfold stop
  linear_combination (Real.sqrt 3 + 3) * hq

lemma shape_bracket {s : ℝ} (hs : 0 < s) (hstop : s < stop) :
    1 < shape s 0 ∧ shape s 0 < 3 := by
  constructor
  · rw [shape_zero]
    have h := slope_strict (show (1:ℝ) ≠ 0 by norm_num) le_rfl hs
    rw [slope_zero] at h
    linarith
  · rw [← shape_stop, shape_zero, shape_zero]
    exact slope_strict one_ne_zero hs.le hstop

lemma shape_far {s : ℝ} (hs : 0 < s) : shape s (1+1/s) = 1 := by
  have hi : 0 < 1/s := by positivity
  have h : s*(1-(1+1/s)^2) = -(2+1/s) := by field_simp; ring
  unfold shape
  dsimp
  rw [h, Real.sqrt_eq_zero_of_nonpos (by linarith), max_eq_right (by linarith)]
  apply (div_eq_iff (by linarith : ((0:ℝ)+1) * -(-(2+1/s)) ≠ 0)).2
  ring

/-- The two mass fractions are chosen to preserve E[x] = 1. -/
def pair (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b) : Cloud Bool where
  w := fun i => if i then (b-1)/(b-a) else (1-a)/(b-a)
  x := fun i => if i then a else b
  wp := by
    have hd := sub_pos.mpr (ha1.trans hb)
    intro i
    cases i
    · exact div_pos (sub_pos.mpr ha1) hd
    · exact div_pos (sub_pos.mpr hb) hd
  xp := by
    intro i
    cases i
    · exact zero_lt_one.trans hb
    · exact ha
  mass := by
    have hd := (sub_pos.mpr (ha1.trans hb)).ne'
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, if_false, if_true]
    field_simp
  sauter := by
    have hd := (sub_pos.mpr (ha1.trans hb)).ne'
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, if_false, if_true]
    field_simp
    ring
  poly := ⟨true, ha1.ne⟩

lemma pair_root {s a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (he : shape s a = shape s b) : bias (pair a b ha ha1 hb) s = 0 := by
  unfold bias
  rw [Fintype.sum_bool]
  change (b-1)/(b-a)*gap a s + (1-a)/(b-a)*gap b s = 0
  rw [gap_shape, gap_shape, he]
  ring

theorem sharpness {t : ℝ} (ht : 0 < t) (htc : t < cutoff) :
    ∃ p : Cloud Bool, liquid p t = mono t := by
  have ht1 := htc.trans cutoff_lt
  set s := odds t
  have hs : 0 < s := odds_pos ht ht1
  have hbnd : s < stop := by
    have hh := (odds_mono ht1 cutoff_lt).mpr htc
    rw [← timeOf_stop, odds_timeOf stop_pos.le] at hh
    exact hh
  obtain ⟨h0,h3⟩ := shape_bracket hs hbnd
  obtain ⟨m, hm, hm3⟩ := exists_between h3
  obtain ⟨a, ⟨ha,ha1⟩, hea⟩ := intermediate_value_Ioo
    (show (0:ℝ) ≤ 1 by norm_num) (shape_cont s).continuousOn
    (show m ∈ Set.Ioo (shape s 0) (shape s 1) from ⟨hm, by rwa [shape_one]⟩)
  have hhi : 1 < 1+1/s := lt_add_of_pos_right _ (by positivity)
  obtain ⟨b, ⟨hb,_⟩, heb⟩ := intermediate_value_Ioo hhi.le
    (shape_cont s).neg.continuousOn
    (show -m ∈ Set.Ioo (-shape s 1) (-shape s (1+1/s)) by
      rw [shape_one, shape_far hs]
      exact ⟨neg_lt_neg hm3, neg_lt_neg (h0.trans hm)⟩)
  have hbm : shape s b = m := neg_injective heb
  refine ⟨pair a b ha ha1 hb, sub_eq_zero.mp ?_⟩
  rw [mass_difference _ ht1, pair_root ha ha1 hb (hea.trans hbm.symm), mul_zero]

theorem exactly_attainable {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (∃ p : Cloud Bool, liquid p t = mono t) ↔ t < cutoff := by
  refine ⟨?_, sharpness ht⟩
  rintro ⟨p, hp⟩
  obtain ⟨c, ⟨_,hc⟩, _, _, hlate⟩ := single_crossing p
  exact lt_of_le_of_lt (le_of_not_gt (fun h => (hlate t h ht1).ne hp.symm)) hc

#print axioms exactly_attainable

lemma root_signs {p : Cloud ι} {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (he : liquid p t = mono t) :
    (∀ u, 0 < u → u < t → liquid p u < mono u) ∧
    (∀ u, t < u → u < 1 → mono u < liquid p u) := by
  obtain ⟨c, _, _, hl, hr⟩ := single_crossing p
  have htc : t = c := le_antisymm
    (le_of_not_gt (fun h => (hr _ h ht1).ne he.symm))
    (le_of_not_gt (fun h => (hl _ ht h).ne he))
  subst c
  exact ⟨hl,hr⟩

/-- At any earlier instant the error sign is unidentifiable from D32 and mass. -/
theorem both_signs {t : ℝ} (ht : 0 < t) (htc : t < cutoff) :
    ∃ p q : Cloud Bool, liquid p t < mono t ∧ mono t < liquid q t := by
  obtain ⟨a, ha, hat⟩ := exists_between ht
  obtain ⟨b, htb, hb⟩ := exists_between htc
  obtain ⟨p, hp⟩ := sharpness (ht.trans htb) hb
  obtain ⟨q, hq⟩ := sharpness ha (hat.trans htc)
  exact ⟨p, q, (root_signs (ht.trans htb) (hb.trans cutoff_lt) hp).1 _ ht htb,
    (root_signs ha (hat.trans (htc.trans cutoff_lt)) hq).2 _ hat (htc.trans cutoff_lt)⟩

#print axioms both_signs

/-! A matched four-moment counterexample with integer counts.
    Diameters are in units of a common length h. Exposure Kt/h² = 5. -/

def A (f : ℝ → ℝ) := f 1 + 6 * f 3 + f 5
def B (f : ℝ → ℝ) := 4 * f 2 + 4 * f 4
def moments (p : (ℝ → ℝ) → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p (fun _ => 1), p (fun d => d), p (fun d => d^2), p (fun d => d^3))

def exactMass (p : (ℝ → ℝ) → ℝ) (e : ℝ) :=
  p (fun d => core (d^2 - e)) / p (fun d => d^3)

def predMass (p : (ℝ → ℝ) → ℝ) (e : ℝ) :=
  mono (e / ((p (fun d => d^3)) / (p (fun d => d^2)))^2)

lemma at_five_A : exactMass A 5 = (48 + 40*Real.sqrt 5) / 288 := by
  have h4 : Real.sqrt 4 = 2 := by norm_num [Real.sqrt_eq_iff_eq_sq]
  have h20 : Real.sqrt 20 = 2*Real.sqrt 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).2
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  norm_num [exactMass, A, core, Real.sqrt_eq_zero_of_nonpos, h4, h20]
  linear_combination (Real.sqrt 5 / 36) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

lemma at_five_B : exactMass B 5 = 44*Real.sqrt 11 / 288 := by
  norm_num [exactMass, B, core, Real.sqrt_eq_zero_of_nonpos]
  linear_combination (Real.sqrt 11 / 72) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)

lemma at_five_mono : predMass A 5 = (199/324)*Real.sqrt (199/324) := by
  unfold predMass mono core
  rw [show 1 - 5 / (A (fun d => d^3) / A (fun d => d^2))^2 = 199/324 by norm_num [A]]
  linear_combination Real.sqrt (199/324) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 199/324)

theorem four_moments :
    moments A = (8,24,80,288) ∧ moments B = (8,24,80,288) ∧
    predMass A 5 = predMass B 5 ∧
    exactMass A 5 < predMass A 5 ∧ predMass A 5 < exactMass B 5 ∧
    29/1000 < exactMass B 5 - exactMass A 5 := by
  have h5 : Real.sqrt 5 < 2237/1000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have h11 : 3316/1000 < Real.sqrt 11 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11), Real.sqrt_nonneg 11]
  have h0 : 783/1000 < Real.sqrt (199/324) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 199/324), Real.sqrt_nonneg (199/324)]
  have h1 : Real.sqrt (199/324) < 784/1000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  refine ⟨by norm_num [moments, A], by norm_num [moments, B],
    by norm_num [predMass,A,B], ?_⟩
  rw [at_five_A, at_five_B, at_five_mono]
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms four_moments

/-! Global extremality, not just a pair of test cases. A single real diameter
in [1,5] is squeezed between cubic minorant and majorant. Summation then
uses precisely M0,M1,M2,M3 and no assumed distribution. -/

def lower (z : ℝ) : ℝ :=
  let q := Real.sqrt 5
  (z-1)*((5*q-9)*z^2+(68-30*q)*z-115+45*q)/2

def upper (z : ℝ) : ℝ := Real.sqrt 11*(z-2)^2*(z+7)/4

lemma core_nonneg (z : ℝ) : 0 ≤ core z := by unfold core; positivity

lemma core_sq {z : ℝ} (hz : 0 ≤ z) : core z ^ 2 = z ^ 3 := by
  unfold core
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hz]

lemma lower_bound {z : ℝ} (hl : 1 ≤ z) (hu : z ≤ 5) :
    lower z ≤ core (z^2-5) := by
  set q := Real.sqrt 5
  have hq : q^2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ q := Real.sqrt_nonneg 5
  have h1 : 2236/1000 < q := by nlinarith
  have h2 : q < 2237/1000 := by nlinarith
  rcases le_total z (47/20) with hz | hz
  · have h3 : 0 ≤ 5*q-9 := by linarith
    have h4 : 0 ≤ 68-30*q := by linarith
    have ha : (5*q-9)*z^2+(68-30*q)*z-115+45*q ≤ 0 := by
      have hs : z^2 ≤ (47/20:ℝ)^2 := by nlinarith
      linarith only [h2,mul_le_mul_of_nonneg_left hs h3,mul_le_mul_of_nonneg_left hz h4]
    apply le_trans _ (core_nonneg _)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) ha) (by norm_num)
  · set y := z - 47/20
    have hy : 0 ≤ y := sub_nonneg.mpr hz
    let R := (101-45*q)/2*y^3 + (5101-2245*q)/40*y^2 +
      (55367-22815*q)/800*y + (-299737+134865*q)/16000
    have hR : 0 ≤ R := by
      have hc1 : 0 < 101-45*q := by linarith
      have hc2 : 0 < 5101-2245*q := by linarith
      have hc3 : 0 < 55367-22815*q := by linarith
      have hc4 : 0 < -299737+134865*q := by linarith
      unfold R
      positivity
    have he : (z^2-5)^3 - lower z ^ 2 = (z-3)^2*(5-z)*R := by
      unfold lower R y
      dsimp
      change (z^2-5)^3 - ((z-1)*((5*q-9)*z^2+(68-30*q)*z-115+45*q)/2)^2 = _
      linear_combination -25/4*(z-3)^4*(z-1)^2*hq
    have hg : lower z ^ 2 ≤ core (z^2-5)^2 := by
      rw [core_sq (by nlinarith : 0 ≤ z^2-5)]
      exact sub_nonneg.mp (he.symm ▸ (show 0 ≤ (z-3)^2*(5-z)*R from
        mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) hR))
    nlinarith only [hg,core_nonneg (z^2-5)]

lemma upper_bound {z : ℝ} (hl : 1 ≤ z) (hu : z ≤ 5) :
    core (z^2-5) ≤ upper z := by
  have hp : 0 ≤ upper z := by
    have hz : 0 < z := by linarith
    unfold upper
    positivity
  by_cases he : z^2 - 5 ≤ 0
  · unfold core
    rw [Real.sqrt_eq_zero_of_nonpos he]
    simpa using hp
  have hz : 11/5 ≤ z := by
    by_contra! hc
    nlinarith
  set y := z-11/5
  have hy : 0 ≤ y := sub_nonneg.mpr hz
  have hyu : y ≤ 14/5 := by unfold y; linarith
  have hcoef : 0 ≤ 627/5 - 18*y - 5*y^2 := by
    linarith only [hyu, pow_le_pow_left₀ hy hyu 2]
  let R := (627/5-18*y-5*y^2)*y^2 + 204/25*y + 12/25
  have hR : 0 ≤ R := by unfold R; positivity
  have H : upper z ^ 2 - (z^2-5)^3 = (z-4)^2*R/16 := by
    unfold upper R y
    linear_combination (z-2)^4*(z+7)^2/16 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)
  have hg : core (z^2-5)^2 ≤ upper z ^ 2 := by
    rw [core_sq (le_of_not_ge he)]
    apply sub_nonneg.mp
    rw [H]
    exact div_nonneg (mul_nonneg (sq_nonneg (z-4)) hR) (by norm_num)
  nlinarith only [hp,hg]

/-- All finite, nonnegative (even non-integer) number weights with these four
    initial moments satisfy the bounds. Both endpoints are attained by A,B. -/
theorem sharp_four_moments (n d : ι → ℝ) (hn : ∀ i, 0 ≤ n i)
    (hd : ∀ i, 1 ≤ d i ∧ d i ≤ 5)
    (hm0 : ∑ i, n i = 8) (hm1 : ∑ i, n i * d i = 24)
    (hm2 : ∑ i, n i * d i ^ 2 = 80) (hm3 : ∑ i, n i * d i ^ 3 = 288) :
    let F := (∑ i, n i * core (d i ^ 2 - 5)) / 288
    exactMass A 5 ≤ F ∧ F ≤ exactMass B 5 := by
  let q := Real.sqrt 5
  let r := Real.sqrt 11
  have hL : ∑ i, n i * lower (d i) = 48 + 40*q := by
    have hi (i : ι) : n i * lower (d i) =
        (115-45*q)/2*n i + (75*q-183)/2*(n i*d i) +
        (77-35*q)/2*(n i*d i^2) + (5*q-9)/2*(n i*d i^3) := by
      unfold lower q
      ring
    simp_rw [hi, sum_add_distrib]
    rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hm0, hm1, hm2, hm3]
    ring
  have hU : ∑ i, n i * upper (d i) = 44*r := by
    have hi (i : ι) : n i * upper (d i) =
        (7*r)*n i + (-6*r)*(n i*d i) + (3*r/4)*(n i*d i^2) +
        (r/4)*(n i*d i^3) := by
      unfold upper r
      ring
    simp_rw [hi, sum_add_distrib]
    rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hm0, hm1, hm2, hm3]
    ring
  dsimp only
  rw [at_five_A, at_five_B]
  constructor
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← hL]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (lower_bound (hd i).1 (hd i).2) (hn i))
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← hU]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (upper_bound (hd i).1 (hd i).2) (hn i))

#print axioms sharp_four_moments
/-- Any deterministic estimator receiving only these four moments has this
    lower bound on its worst absolute error, irrespective of its form. -/
theorem minimax_lower (T : (ℝ × ℝ × ℝ × ℝ) → ℝ) :
    (exactMass B 5 - exactMass A 5)/2 ≤
    max |T (moments A) - exactMass A 5| |T (moments B) - exactMass B 5| := by
  obtain ⟨ha,hb,_⟩ := four_moments
  rw [ha,hb]
  set v := T (8,24,80,288)
  have h1 := le_max_left |v - exactMass A 5| |v - exactMass B 5|
  have h2 := le_max_right |v - exactMass A 5| |v - exactMass B 5|
  linarith only [h1,h2,le_abs_self (v-exactMass A 5),neg_le_abs (v-exactMass B 5)]

/-- The interval midpoint meets the lower bound throughout the feasible set. -/
theorem minimax_upper {m : ℝ} (hl : exactMass A 5 ≤ m) (hu : m ≤ exactMass B 5) :
    |(exactMass A 5 + exactMass B 5)/2 - m| ≤ (exactMass B 5 - exactMass A 5)/2 := by
  rw [abs_le]
  constructor <;> linarith

#print axioms minimax_lower
#print axioms minimax_upper
end Spray
