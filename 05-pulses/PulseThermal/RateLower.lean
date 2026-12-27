import PulseThermal.RateAffine
import PulseThermal.RateMargin

/-! Explicit lower bound for the noisy free-time problem.
The cost is quadratic in the separation plus an inverse-gap term. -/
noncomputable section
open Set
namespace PulseThermal.Free

def kappa := margin/4

theorem kappa_box : kappa ∈ Ioc (0:ℝ) 0.001 := by
  unfold kappa
  refine ⟨div_pos margin_pos (by norm_num),?_⟩
  unfold margin
  linarith only [Real.exp_le_one_iff.mpr (by norm_num : (-84:ℝ) ≤ 0)]

variable {u v b c e r w p A B C l t s z : ℝ}

theorem Framed.charge (f : Framed u v b c) (he : 0 ≤ e) :
    0.01*e/(v-u) ≤ cost b c e := by
  have h0 := sub_pos.mpr f.sep
  have h1 := mul_le_mul_of_nonneg_right (neg_le_abs b) h0.le
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self c) h0.le
  have h : 0.01 ≤ (|b|+|c|)*(v-u) := by linarith only [h1,h2,f.left,f.right]
  rw [div_le_iff₀ h0,cost]
  linarith only [mul_le_mul_of_nonneg_right h he]

theorem Located.penalty (m : Located A B C p freeRadius l t s z)
    (hu : 0 < u) (hv : u < v) (he : 0 ≤ e) (hr : r ≤ 0.0013)
    (h : noisy (1/2) u v e r) :
    freeRadius + kappa*(v-u)^2 + 0.01*e/(v-u) ≤ r ∧
    freeRadius + margin*(p-u)^2 ≤ r ∧ freeRadius + margin*(p-v)^2 ≤ r := by
  obtain ⟨a,b,c,H⟩ := h.plane_bound Half.unit.1 hu (hu.trans hv) he
  have h0 : 0 ≤ cost b c e := mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) he
  have h₁ : r-cost b c e ∈ allBounds (1/2) :=
    ⟨u,v,hu,hv,(affine Half.unit.1 hu (hu.trans hv)).mpr ⟨a,b,c,H⟩⟩
  have hp : p < 1 := m.window.2.trans_lt (by norm_num)
  have hn := (m.toRipple.infimum hp).1.1 h₁
  have hf := framed hu hv ((sub_le_self r h0).trans hr) H
  have heq : freeRadius+(r-cost b c e-freeRadius) = r-cost b c e := by ring
  have hh : ∀ y ∈ UnitSeg, |kernel (1/2) y-plane u v a b c y| ≤
      freeRadius+(r-cost b c e-freeRadius) := by rw [heq]; exact H
  have hg := m.growth hf (sub_nonneg.mpr hn) hh
  have hgap := m.gap hf (sub_nonneg.mpr hn) hh
  unfold kappa
  exact ⟨by linarith only [hgap,hf.charge he],by linarith only [hg.1,h0],
    by linarith only [hg.2,h0]⟩

theorem inevitable (hw : w ∈ Ioc (0:ℝ) 0.1) (h : r ∈ noiseBounds (1/2) (w^3)) :
    freeRadius + kappa*w^2 ≤ r := by
  obtain ⟨u,v,hu,hv,hn⟩ := h
  obtain ⟨A,B,C,p,l,t,s,z,m,_⟩ := located
  have hκ := kappa_box
  have hw0 := hw.1
  by_cases hr : r ≤ 0.0013
  · have hg := (m.penalty hu hv (pow_nonneg hw0.le _) hr hn).1
    have hd := sub_pos.mpr hv
    rcases le_total w (v-u) with h1|h1
    · have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0.le h1 2) hκ.1.le
      have h3 : 0 ≤ 0.01*w^3/(v-u) := by positivity
      linarith only [h2,h3,hg]
    have h2 : 0.01*w^2 ≤ 0.01*w^3/(v-u) := by
      rw [le_div_iff₀ hd]
      linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg w)]
    have h3 := mul_le_mul_of_nonneg_right hκ.2 (sq_nonneg w)
    linarith only [h2,h3,hg,mul_nonneg hκ.1.le (sq_nonneg (v-u)),sq_nonneg w]
  have h2 := pow_le_pow_left₀ hw0.le hw.2 2
  have h3 := mul_le_mul hκ.2 h2 (sq_nonneg w) (by norm_num)
  linarith only [m.room,h3,hr]

theorem Located.near (m : Located A B C p freeRadius l t s z)
    (hw : w ∈ Ioc (0:ℝ) 0.01) (hu : 0 < u) (hv : u < v)
    (h : noisy (1/2) u v (w^3) r) (hr : r ≤ freeRadius + 0.6*w^2) :
    w/60 ≤ v-u ∧ margin*(p-u)^2 ≤ 0.6*w^2 ∧ margin*(p-v)^2 ≤ 0.6*w^2 := by
  have hp := hw.1
  have hu' : r ≤ 0.0013 := by
    linarith only [hr,m.room,pow_le_pow_left₀ hp.le hw.2 2]
  obtain ⟨hg,hl,hh⟩ := m.penalty hu hv (pow_nonneg hp.le _) hu' h
  refine ⟨?_,by linarith only [hr,hl],by linarith only [hr,hh]⟩
  have hd : 0.01*w^3/(v-u) ≤ 0.6*w^2 := by
    linarith only [hg,hr,mul_nonneg kappa_box.1.le (sq_nonneg (v-u))]
  rw [div_le_iff₀ (sub_pos.mpr hv)] at hd
  exact le_of_mul_le_mul_left (by linarith only [hd]) (sq_pos_of_pos hp)

end PulseThermal.Free
