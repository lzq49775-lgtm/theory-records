import FiveCore

/-! A single supporting quadratic at 1/5 replaces root-finding and the old F'' estimate. -/
noncomputable section
namespace Five
open Finset Real
set_option maxHeartbeats 1000000

structure Coeff (c q b : ℝ) : Prop where
  hc : 13090/100000 ≤ c ∧ c ≤ 13091/100000
  hq : 27527/100000 ≤ q ∧ q ≤ 27528/100000
  hb : 442/1000 ≤ b ∧ b ≤ 443/1000
  he : (1/5-c)*q^2 = c/25

private theorem mul_est {c q b : ℝ} (h : Coeff c q b) :
    19/1000 ≤ (1/5-c)*q ∧ (1/5-c)*q ≤ 191/10000 ∧
    0 ≤ 2*c/5-q^2+2*(1/5-c)*q*(617/1000) ∧
    -7/1000 ≤ 2*c/5-q^2+2*(1/5-c)*q*(442/1000) ∧
    2*c/5-q^2+2*(1/5-c)*q*(443/1000) ≤ 0 := by
  obtain ⟨⟨cl,cu⟩,⟨ql,qu⟩,_⟩ := h
  have q0 : 0 ≤ q := by linarith
  have l : (1/5-13091/100000)*(27527/100000) ≤ (1/5-c)*q :=
    mul_le_mul (by linarith) ql (by norm_num) (by linarith)
  have u : (1/5-c)*q ≤ (1/5-13090/100000)*(27528/100000) :=
    mul_le_mul (by linarith) qu q0 (by norm_num)
  have q2l : (27527/100000 : ℝ)^2 ≤ q^2 := by nlinarith
  have q2u : q^2 ≤ (27528/100000 : ℝ)^2 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem reduce_poly {c q d y m : ℝ}
    (he : (1/5-c)*q^2 = c/25)
    (hx : 0 ≤ d+1/5-c) (hy : 0 ≤ y) (hym : y ≤ q - m*d)
    (hp : 0 ≤ d*(2*c/5-q^2+2*(1/5-c)*q*m) + d^2*(c+2*q*m-(d+1/5-c)*m^2)) :
    (d+1/5-c)*y^2 ≤ c*(d+1/5)^2 := by
  have hu : y^2 ≤ (q-m*d)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hu hx]

/-- Scalar closure after applying one supporting parabola to the side lengths. -/
theorem scalar {ι : Type*} (s : Finset ι) (w : ι → ℝ) {c q b x y : ℝ}
    (h : Coeff c q b) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (h2 : ∑ i ∈ s, (w i)^2 = x)
    (hx : x ≤ 1/2) (hy : 0 ≤ y)
    (hyt : y ≤ q - b*(x-1/5) - ∑ i ∈ s, w i * (w i - 1/5)^2) :
    (x-c)*y^2 ≤ c*x^2 := by
  obtain ⟨pl,pu,pm,pa,pb⟩ := mul_est h
  obtain ⟨⟨cl,cu⟩,⟨ql,qu⟩,⟨bl,bu⟩,he⟩ := h
  by_cases hxc : x ≤ c
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxc) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _))
  let d := x - 1/5
  have hd : x = d+1/5 := by unfold d; ring
  have hp : 0 ≤ d+1/5-c := by linarith
  have hn : 0 ≤ ∑ i ∈ s, w i * (w i - 1/5)^2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  rw [hd]
  rcases le_total d 0 with hd0 | hd0
  · refine reduce_poly (m := 443/1000) he hp hy ?_ ?_
    · rw [hd] at hyt
      linarith [mul_le_mul_of_nonpos_right bu hd0]
    · have hn2 : 0 ≤ c+2*q*(443/1000)-(d+1/5-c)*(443/1000)^2 := by linarith
      exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos hd0 pb)
        (mul_nonneg (sq_nonneg _) hn2)
  rcases le_total d (1/40) with hs | hs
  · let m := 617/1000 - 7*d
    have ml : 442/1000 ≤ m := by unfold m; linarith
    have mu : m ≤ 617/1000 := sub_le_self _ (mul_nonneg (by norm_num) hd0)
    refine reduce_poly (m := m) he hp hy ?_ ?_
    · have hm := moment s w d hw h1 (h2.trans hd) hd0 hs
      rw [hd] at hyt
      unfold m
      linarith [mul_le_mul_of_nonneg_right bl hd0]
    · have hsq : m^2 ≤ (617/1000 : ℝ)^2 := by nlinarith
      have hm2 : (d+1/5-c)*m^2 ≤ (1/10)*(617/1000)^2 :=
        mul_le_mul (by linarith) hsq (sq_nonneg _) (by norm_num)
      have hqm : 27527/100000*(442/1000) ≤ q*m :=
        mul_le_mul ql ml (by norm_num) (by linarith)
      have hq2 : 0 ≤ c + 2*q*m - (d+1/5-c)*m^2 - 14*(1/5-c)*q := by linarith
      have hh := add_nonneg (mul_nonneg hd0 pm) (mul_nonneg (sq_nonneg d) hq2)
      unfold m at *
      linarith only [hh]
  · refine reduce_poly (m := 442/1000) he hp hy ?_ ?_
    · rw [hd] at hyt
      linarith [mul_le_mul_of_nonneg_right bl hd0]
    · have hq2 : 3/10 ≤ c+2*q*(442/1000)-(d+1/5-c)*(442/1000)^2 := by linarith
      have hl : 0 ≤ 2*c/5-q^2+2*(1/5-c)*q*(442/1000) +
          d*(c+2*q*(442/1000)-(d+1/5-c)*(442/1000)^2) := by
        linarith [mul_le_mul_of_nonneg_left hq2 hd0]
      linarith only [mul_nonneg hd0 hl]

/-- Removing the normalization. A denotes twice the absolute signed area. -/
theorem unscale {L Q A c x y : ℝ} (hc : 0 < c) (hl : 0 < L) (hx : 0 < x)
    (ha : 2*A = y*L^2) (hm : A^2 ≤ x*L^2*(Q-x*L^2/4))
    (hs : (x-c)*y^2 ≤ c*x^2) : A^2 ≤ c*L^2*Q := by
  have h0 : 0 ≤ c * (x*L^2*(Q-x*L^2/4) - A^2) :=
    mul_nonneg hc.le (sub_nonneg.mpr hm)
  have h1 := mul_le_mul_of_nonneg_right hs (show 0 ≤ L^4 by positivity)
  have h2 := congrArg (fun v : ℝ => v^2*(x-c)) ha
  dsimp at h2
  apply le_of_mul_le_mul_left _ hx
  linarith only [h0,h1,h2]

#print axioms scalar
#print axioms unscale
end Five
