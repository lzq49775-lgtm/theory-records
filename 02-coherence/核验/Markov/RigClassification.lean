import RigRing

/-! Sufficiency and exact characterization of pseudo-entropy equality. -/
noncomputable section
namespace Five.Bridge.Rigid
open Finset Real
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] {μ : ι → ℝ} {k : ι → ι → ℝ} {v : ι → ℂ}
    {r ω p A B : ℝ}

private lemma ring_sum (e : Fin 5 ≃ ι) (hμ : ∀ i, μ i = p)
    (ha : ∀ n : Fin 5, k (e n) (e (n+1)) = A)
    (hb : ∀ n : Fin 5, k (e n) (e (n-1)) = B)
    (hn : ∀ n m : Fin 5, m ≠ n → m ≠ n+1 → m ≠ n-1 → k (e n) (e m) = 0) :
    sigmaPS (flow μ k) = 5 * (eps (p*A) (p*B) + eps (p*B) (p*A)) := by
  let g (i j : ι) := eps (flow μ k i j) (flow μ k j i)
  have hr (n : Fin 5) : (∑ m : Fin 5, g (e n) (e m)) =
      eps (p*A) (p*B) + eps (p*B) (p*A) := by
    calc
      _ = ∑ m : Fin 5, ((if m = n+1 then eps (p*A) (p*B) else 0) +
                         (if m = n-1 then eps (p*B) (p*A) else 0)) := by
        refine sum_congr rfl (fun m _ => ?_)
        have hdiff := (by decide : ∀ n : Fin 5, n+1 ≠ n-1) n
        by_cases hm : m = n+1
        · subst m
          have he := hb (n+1)
          rw [add_sub_cancel_right] at he
          simp only [g,flow,hμ,ha n,he,if_true,if_neg hdiff,add_zero]
        by_cases hm' : m = n-1
        · subst m
          have he := ha (n-1)
          rw [sub_add_cancel] at he
          simp only [g,flow,hμ,hb n,he,if_true,if_neg hdiff.symm,zero_add]
        rw [if_neg hm,if_neg hm',zero_add]
        by_cases h : m = n
        · simp [h,g,eps]
        have h' := hn m n (Ne.symm h)
          (fun hu => hm' (eq_sub_iff_add_eq.mpr hu.symm))
          (fun hu => hm (eq_sub_iff_add_eq.mp hu).symm)
        simp [g,flow,hn n m h hm hm',h',eps]
      _ = _ := by simp [sum_add_distrib]
  calc
    _ = ∑ n : Fin 5, ∑ j, g (e n) j := (Equiv.sum_comp e (fun i => ∑ j, g i j)).symm
    _ = ∑ n : Fin 5, ∑ m : Fin 5, g (e n) (e m) :=
      sum_congr rfl (fun n _ => (Equiv.sum_comp e (g (e n))).symm)
    _ = _ := by simp [hr]; ring

private lemma scalar_ring {s : ℝ} (hs : s = 1 ∨ s = -1) (hp : 0 < p)
    (hl : 0 ≤ B) (hm : B < A) :
    p*((A-B)*(s*Real.sin phi))^2 = k0*((A+B)*(1-Real.cos phi)) *
      (5 * (eps (p*A) (p*B) + eps (p*B) (p*A))) := by
  have hz : 0 < A+B := add_pos_of_pos_of_nonneg (hl.trans_lt hm) hl
  have h1 : 1 + Real.cos phi = 10*k0 := by
    unfold phi k0
    rw [Real.cos_two_mul,Real.cos_pi_div_five]
    linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have h2 : (Real.sin phi)^2 = (10*k0)*(1-Real.cos phi) := by
    rw [← h1]
    linarith only [Real.sin_sq_add_cos_sq phi]
  have h3 : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  rw [mul_pow,mul_pow,h3,h2]
  unfold eps
  rw [add_comm (p*B) (p*A),← mul_add,← mul_sub,← mul_sub]
  field_simp
  ring

theorem mode_sufficient (hp : 0 < p) (h : RingCase μ k v r ω p) :
    p*ω^2 = k0*r*sigmaPS (flow μ k) := by
  obtain ⟨e,A,B,s,hb,hab,hs,_,hμ,ha',hb',hn,_,_,hr,hw⟩ := h
  rw [ring_sum e hμ ha' hb' hn,← hr,← hw]
  exact scalar_ring hs hp hb hab

/-- The pseudo-entropy equality cases, including one-way rings.
The theorem is conditional only on the model and non-real eigenmode. -/
theorem mode_iff (hk : ∀ i j, 0 ≤ k i j) (hc : connected k)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i) (hb : balanced (flow μ k))
    (hv : v ≠ 0) (hm : mode k v r ω) (hω : ω ≠ 0) :
    p*ω^2 = k0*r*sigmaPS (flow μ k) ↔ RingCase μ k v r ω p :=
  ⟨mode_necessary hk hc hp hl hb hv hm hω,mode_sufficient hp⟩

omit [Fintype ι] in
/-- Under two-way support the reverse rate in any ring labeling is positive. -/
theorem backward_positive (hs : ∀ i j, 0 < k i j ↔ 0 < k j i)
    (e : Fin 5 ≃ ι) (hl : 0 ≤ B) (hm : B < A)
    (ha : ∀ n : Fin 5, k (e n) (e (n+1)) = A)
    (hb : ∀ n : Fin 5, k (e n) (e (n-1)) = B) : 0 < B := by
  have h := (hs (e 0) (e (0+1))).mp ((ha 0).symm ▸ hl.trans_lt hm)
  have h' := hb (0+1)
  rw [add_sub_cancel_right] at h'
  rwa [h'] at h

end Five.Bridge.Rigid
