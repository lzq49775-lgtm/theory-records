import PathPotential
import Batteries.Tactic.OpenPrivate

/-! Rigidity of the normalized side lengths at equality. We reuse internal
lemmas of the audited original package without changing that package. -/
open private Five.support from FiveTangent
open private Five.sums Five.projections Five.sum_get Five.midpoint_squares Five.B_nonneg Five.dot from FivePolygon
noncomputable section
namespace Five.Bridge.Rigid
open Real Finset
set_option maxHeartbeats 1500000

private lemma b_inside : 442/1000 < b0 ∧ b0 < 443/1000 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hr := Real.sqrt_nonneg 5
  have cl : 130901/1000000 ≤ k0 := by unfold k0; nlinarith
  have cu : k0 ≤ 130902/1000000 := by unfold k0; nlinarith
  have hcos : cos (π*(1/5)) = (1+√5)/4 := by rw [← div_eq_mul_one_div, cos_pi_div_five]
  have hh : (cos (π*(1/5)))^2 = 5*k0 := by rw [hcos]; unfold k0; nlinarith
  have hh' : (sin (π*(1/5)))^2 = 1-5*k0 := by linarith [sin_sq_add_cos_sq (π*(1/5))]
  have hz : 0 < 1-5*k0 := by linarith
  have hl' : 442/1000 + 5*(27528/100000) < π*(1/5)/(1-5*k0) := by
    rw [lt_div_iff₀ hz]
    have hpi := Real.pi_gt_d4
    norm_num at hpi
    linarith
  have hu' : π*(1/5)/(1-5*k0) < 443/1000 + 5*(27527/100000) := by
    rw [div_lt_iff₀ hz]
    have hpi := Real.pi_lt_d4
    norm_num at hpi
    linarith
  obtain ⟨hl,hu⟩ := constants.hq
  unfold b0
  rw [hh']
  unfold q0 at hl hu
  constructor <;> linarith

/-- The scalar comparison permits an interval of slopes. Touching the
true support at an interior slope forces x = 1/5. -/
private lemma sides {n : ℕ} (w : Fin n → ℝ) {x y : ℝ}
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1/2)
    (h1 : ∑ i, w i = 1) (h2 : ∑ i, (w i)^2 = x)
    (hx : 0 < x) (hy : 0 ≤ y)
    (ha : y ≤ ∑ i, w i ^ 2 * cotW (w i))
    (hlo : k0*x^2 ≤ (x-k0)*y^2) :
    x = 1/5 ∧ y = q0 ∧ n = 5 := by
  have hxc : 0 < x-k0 := by
    by_contra! h
    exact not_le_of_gt (mul_pos kpos (pow_pos hx 2))
      (hlo.trans (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)))
  have hx' : x ≤ 1/2 := by
    have h : ∑ i, w i ^ 2 ≤ ∑ i, (1/2)*w i := by
      refine sum_le_sum fun i _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hw i).2 (hw i).1.le
    rwa [h2,← mul_sum,h1,mul_one] at h
  let τ := ∑ i, w i * (w i - 1/5)^2
  have touch (b : ℝ) (hb : 442/1000 ≤ b ∧ b ≤ 443/1000) :
      q0 - b*(x-1/5) - τ ≤ y := by
    by_contra! h
    have hc : Coeff k0 q0 b := ⟨constants.hc,constants.hq,hb,constants.he⟩
    have hs := scalar univ w hc (fun i _ => (hw i).1.le) h1 h2 hx' (hy.trans h.le) le_rfl
    exact not_le_of_gt (mul_lt_mul_of_pos_left (sq_lt_sq₀ hy (hy.trans h.le) |>.mpr h) hxc)
      (hs.trans hlo)
  have ht : y ≤ q0 - b0*(x-1/5) - τ := by
    have h : ∑ i, w i^2 * cotW (w i) ≤ ∑ i,
        (q0*w i - b0*((w i)^2 - 1/5*w i) - w i*(w i - 1/5)^2) := by
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_le_mul_of_nonneg_left (Five.support (hw i)) (hw i).1.le]
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,
      ← mul_sum,h1,h2] at h
    dsimp [τ]
    linarith only [ha,h]
  have hx5 : x = 1/5 := by
    rcases lt_trichotomy x (1/5) with h|h|h
    · have hp := mul_pos (sub_pos.mpr b_inside.2) (sub_pos.mpr h)
      linarith only [hp,ht,touch (443/1000) (by constructor <;> norm_num)]
    · exact h
    · have hp := mul_pos (sub_pos.mpr b_inside.1) (sub_pos.mpr h)
      linarith only [hp,ht,touch (442/1000) (by constructor <;> norm_num)]
  rw [hx5] at ht hlo
  have hq : q0 ≤ y := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left ((sq_lt_sq₀ hy (hy.trans h.le)).mpr h)
      (show 0 < 1/5-k0 by rwa [hx5] at hxc)
    linarith only [hh,hlo,constants.he]
  have hτ (i : Fin n) (_ : i ∈ univ) := mul_nonneg (hw i).1.le (sq_nonneg (w i-1/5))
  have hτ0 : 0 ≤ τ := sum_nonneg hτ
  have he : τ = 0 := by linarith
  have hv (i : Fin n) : w i = 1/5 := by
    have hu := (sum_eq_zero_iff_of_nonneg hτ).mp he i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hu).resolve_left (hw i).1.ne'))
  refine ⟨hx5,by linarith,?_⟩
  simp only [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  have h : (n : ℝ) = 5 := by linarith
  exact_mod_cast h

theorem normalized_eq (l : List Edge) (z : Pt) (hd : displacement l = 0)
    (hl : total l = 1) (hw : ∀ e ∈ l, 0 < e.2 ∧ norm2 e.1 = e.2^2)
    (he : k0 * Q z l ≤ area l ^ 2) :
    l.length = 5 ∧ B l = 1/5 ∧ 2*|area l| = q0 ∧
      area l ^ 2 = B l * (Q z l - B l/4) := by
  have cap (e : Edge) (h : e ∈ l) : e.2 ≤ 1/2 := by
    have hs := (Five.projections e (hw e h) l hw).2 h
    rw [hd,hl,show Five.dot e.1 0 = 0 by simp [Five.dot]] at hs
    apply le_of_mul_le_mul_left _ (hw e h).1
    linarith only [hs]
  have hb : 0 < B l := by
    cases l with
    | nil => simp [total] at hl
    | cons e l =>
      rw [B,(hw e (by simp)).2]
      exact add_pos_of_pos_of_nonneg (pow_pos (hw e (by simp)).1 2) (Five.B_nonneg l)
  have hm := midpoint l z hd hb
  rw [sq_abs] at hm
  have hlo : k0*(B l)^2 ≤ (B l-k0)*(2*|area l|)^2 := by
    rw [mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left hm kpos.le,mul_le_mul_of_nonneg_left he hb.le]
  let w : Fin l.length → ℝ := fun i => (l.get i).2
  obtain ⟨ht,hs,hc⟩ := Five.sums l fun e he => (hw e he).2
  have ht' := (Five.sum_get l (fun e => e.2)).trans (ht.trans hl)
  have hs' := (Five.sum_get l (fun e => e.2^2)).trans hs
  have hc' := (Five.sum_get l (fun e => e.2^2 * cotW e.2)).trans hc
  have ha := closed_chain l (fun e he => (hw e he).1) hl hd
  obtain ⟨hx,hy,hn⟩ := sides w (fun i => ⟨(hw _ (l.get_mem i)).1,cap _ (l.get_mem i)⟩)
    ht' hs' hb (show 0 ≤ 2*|area l| by positivity) (ha.trans_eq hc'.symm) hlo
  refine ⟨hn,hx,hy,le_antisymm hm ?_⟩
  have heq := constants.he
  rw [← hy,mul_pow,sq_abs] at heq
  rw [hx]
  apply le_of_mul_le_mul_left _ kpos
  linarith only [heq,he]

end Five.Bridge.Rigid
