import GainCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace Gain
open Real
variable {t : ℝ} {k : ℕ} {v : S}

/-- The least constant needed in (7). -/
def ratios : Set ℝ := {r | ∃ a : ℝ, 0 < a ∧ r = (1-exp (-a))^2/a}
def sigma : ℝ := sSup ratios

theorem ratios_bdd : BddAbove ratios := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a,ha,rfl⟩
  rw [div_le_iff₀ ha]
  have hl := exp_pos (-a)
  have hh := exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)
  nlinarith [add_one_le_exp (-a)]

theorem sigma_pos : 0 < sigma := by
  have h : 0 < 1 - exp (-1) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  exact lt_of_lt_of_le (show 0 < (1-exp (-1))^2/1 by positivity)
    (le_csSup ratios_bdd ⟨1,one_pos,rfl⟩)

theorem sigma_ineq {e : ℝ} (he : 0 < e) (hb : e < 1) :
    (1-e)^2 ≤ sigma*(-log e) := by
  have hl := neg_pos.mpr (log_neg he hb)
  apply (div_le_iff₀ hl).mp
  apply le_csSup ratios_bdd
  exact ⟨_,hl, by rw [neg_neg, exp_log he]⟩

def rise (t : ℝ) := (1-t)/t

theorem rise_pos (ht : 0 < t) (hb : t < 1) : 0 < rise t :=
  div_pos (sub_pos.mpr hb) ht

theorem ratio_bounds (ht : 0 < t) (hb : t < 1) (q : Ratio t) :
    q.R ≤ q.r ∧ q.R * (1+t) ≤ 2*t ∧ rise t * q.R ≤ 2*q.r*(1-q.R) := by
  have h := mul_nonneg (sub_nonneg.mpr q.rb.le) q.Rp.le
  have h1 := mul_nonneg (sub_nonneg.mpr hb.le) h
  have h2 := mul_nonneg ht.le (sub_nonneg.mpr q.rb.le)
  have h3 := mul_nonneg (sub_nonneg.mpr hb.le) q.rp.le
  have h4 := mul_nonneg (sub_nonneg.mpr hb.le)
    (mul_nonneg q.rp.le (sub_nonneg.mpr q.Rb.le))
  refine ⟨by linarith only [q.link,h3,h4], by linarith only [q.link,h1,h2], ?_⟩
  rw [rise, div_mul_eq_mul_div, div_le_iff₀ ht]
  linarith only [q.link,h,mul_nonneg ht.le h]

theorem log_cost {a d r : ℝ} (ha : a < 1) (hd : 0 ≤ d)
    (hc : d*a ≤ r*(1-a)) : d*(-log (1-a)) ≤ r := by
  have hp := sub_pos.mpr ha
  rw [← log_inv]
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hp)) hd).trans ?_
  apply le_of_mul_le_mul_right _ hp
  have he : (d*((1-a)⁻¹ - 1))*(1-a) = d*a := by field_simp
  rw [he]
  exact hc

/-- The secant lies between the two derivatives. The last inequality is
the pointwise bound used for the cubic receiver estimate. -/
theorem atom_geometry (ht : 0 < t) (hb : t < 1) (h : Atom t k v) :
    v.z = 1 ∧ 0 < v.E ∧ v.E < 1 ∧ 0 ≤ v.F ∧ v.F ≤ v.E ∧ v.E ≤ v.J ∧
    (1-v.E)^2 ≤ 2*(1-v.J) := by
  induction h with
  | start _ q =>
    dsimp [seed]
    have hr := (ratio_bounds ht hb q).1
    have hp : 0 < 1-q.R/2 := by linarith [q.Rb]
    have hv := mul_nonneg q.Rp.le (mul_nonneg (sub_nonneg.mpr hb.le) hp.le)
    have hw := mul_nonneg q.Rp.le (mul_nonneg ht.le hp.le)
    exact ⟨rfl, hp, by linarith [q.Rp], by linarith [q.rb], by linarith,
      by linarith only [hv], by linarith only [hw,sq_nonneg q.R]⟩
  | @next j w q _ ih =>
    obtain ⟨hz,he,hE,hf,hfe,hej,hj⟩ := ih
    have hr := (ratio_bounds ht hb q).1
    have hp := sub_pos.mpr q.Rb
    have hs : 0 < 1-q.R/2 := by linarith [q.Rb]
    dsimp [shift]
    refine ⟨hz, mul_pos hp he, by nlinarith [q.Rp],
      mul_nonneg (sub_nonneg.mpr q.rb.le) hf,
      mul_le_mul (by linarith) hfe hf hp.le, ?_, ?_⟩
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hej hp.le)
        (by have := q.Rp; have := sub_pos.mpr hb; positivity)
    · have h0 := mul_nonneg (sub_nonneg.mpr hE.le)
        (sub_nonneg.mpr (show (1-q.R)*w.E ≤ 1 by nlinarith [q.Rp]))
      linarith only [mul_le_mul_of_nonneg_left hj hp.le,
        mul_nonneg q.Rp.le h0, mul_nonneg (mul_nonneg q.Rp.le hs.le) (mul_nonneg ht.le he.le)]

theorem atom_log (ht : 0 < t) (hb : t < 1) (h : Atom t k v) :
    0 ≤ v.b ∧ v.b ≤ 1 ∧ rise t * (-log v.E) ≤ 4*v.p-2*v.b := by
  have hd := (rise_pos ht hb).le
  induction h with
  | start _ q =>
    have hc := (ratio_bounds ht hb q).2.2
    have hl := log_cost (show q.R/2 < 1 by linarith [q.Rb]) hd
      (r:=q.r) (by linarith only [hc,mul_nonneg q.rp.le q.Rp.le])
    dsimp [seed]
    exact ⟨by linarith [q.rp], by linarith [q.rb], by linarith only [hl]⟩
  | @next j w q hw ih =>
    obtain ⟨hz,he,_⟩ := atom_geometry ht hb hw
    have hl := log_cost q.Rb hd (ratio_bounds ht hb q).2.2
    dsimp [shift]
    rw [hz,log_mul (sub_pos.mpr q.Rb).ne' he.ne']
    exact ⟨mul_nonneg q.rp.le (sub_nonneg.mpr ih.2.1),
      by linarith only [q.rb,mul_nonneg q.rp.le ih.1],
      by linarith only [hl,ih.2.2,mul_nonneg (sub_nonneg.mpr q.rb.le) ih.1]⟩

def cap (t : ℝ) := 2*t/(1+3*t)

theorem cap_pos (ht : 0 < t) : 0 < cap t := by unfold cap; positivity

/-- Two simultaneous potential bounds replace the alternating-series argument. -/
theorem atom_cap (ht : 0 < t) (hb : t < 1) (h : Atom t k v) :
    0 ≤ v.a ∧ v.a ≤ temp t v ∧ 0 ≤ v.c ∧ v.c ≤ k*cap t*temp t v ∧
    v.c-v.a ≤ (k-1:ℝ)*cap t*temp t v := by
  let ρ := 2*t/(1+t)
  have hp : 0 < ρ := by unfold ρ; positivity
  have hρ : ρ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+t)).mpr (by linarith)
  have hc : ρ - ρ*cap t = cap t := by unfold ρ cap; field_simp; ring
  have hm := cap_pos ht
  induction h with
  | start j q =>
    have hr : q.R ≤ ρ := (le_div_iff₀ (by positivity : 0 < 1+t)).mpr
      (ratio_bounds ht hb q).2.1
    have hy : 0 < temp t (seed q) := by
      dsimp [temp,seed]
      linarith only [ht,mul_nonneg (sub_nonneg.mpr hb.le) q.Rp.le]
    have h1 : q.R/2 ≤ cap t := by linarith only [hr,hc,mul_le_mul_of_nonneg_right hρ hm.le]
    change 0 ≤ q.R/2*temp t (seed q) ∧ q.R/2*temp t (seed q) ≤ temp t (seed q) ∧
      0 ≤ q.R/2*temp t (seed q) ∧ q.R/2*temp t (seed q) ≤ _ ∧ _
    have ha := mul_nonneg (half_pos q.Rp).le hy.le
    refine ⟨ha, mul_le_of_le_one_left hy.le (by linarith), ha, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ (j:ℝ) by positivity]) hy.le
    · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have h0 : (seed q).c - (seed q).a = 0 := sub_self _
      rw [h0]; positivity
  | @next j w q hw ih =>
    obtain ⟨ha,haT,hc0,hcT,hca⟩ := ih
    obtain ⟨_,he,_⟩ := atom_geometry ht hb hw
    have hr : q.R ≤ ρ := (le_div_iff₀ (by positivity : 0 < 1+t)).mpr
      (ratio_bounds ht hb q).2.1
    let T := temp t (shift q w)
    have hD := mul_nonneg q.Rp.le (mul_nonneg (sub_nonneg.mpr hb.le) he.le)
    have hT : temp t w ≤ T := by dsimp [T,temp,shift]; linarith only [hD]
    have hm1 : temp t w ≤ w.z-(1-q.R/2)*(1-t)*w.E := by
      dsimp [temp]; linarith only [hD]
    have hm2 : w.z-(1-q.R/2)*(1-t)*w.E ≤ T := by
      dsimp [T,temp,shift]; linarith only [hD]
    have h3 : 0 ≤ w.z-(1-q.R/2)*(1-t)*w.E-w.a := sub_nonneg.mpr (haT.trans hm1)
    have ha0 := mul_nonneg q.Rp.le h3
    have ha1 : (shift q w).a ≤ ρ*(T-w.a) :=
      mul_le_mul hr (by linarith only [hm2]) h3 hp.le
    have hj : 0 ≤ (j:ℝ)-1 := by cases hw <;> simp
    have h4 := hcT.trans (mul_le_mul_of_nonneg_left hT (by positivity))
    have h5 := hca.trans (mul_le_mul_of_nonneg_left hT (by positivity))
    have hT0 := ha.trans (haT.trans hT)
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    change _ ∧ _ ≤ T ∧ 0 ≤ w.c+(shift q w).a ∧ w.c+(shift q w).a ≤ _ ∧
      w.c+(shift q w).a-(shift q w).a ≤ _
    refine ⟨ha0, ha1.trans ?_, add_nonneg hc0 ha0, ?_, by rw [add_sub_cancel_right]; exact h4⟩
    · exact (mul_le_of_le_one_left (sub_nonneg.mpr (haT.trans hT)) hρ).trans
        (sub_le_self _ ha)
    · change _ ≤ _ * T
      linarith only [ha1, mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hρ),
        mul_le_mul_of_nonneg_left h5 hp.le, congrArg (· * T) hc]

end Gain
