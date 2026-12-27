import GainOptimum

noncomputable section
namespace Gain
open Bridge HeatSplit

variable {n c x y : ℝ} {l : List Stage}

/-- Both secant comparisons use actual nominal scores. The first branch
is nominal at its lower flow, the second at its higher flow. -/
theorem sec_bounds (hn : 2 ≤ n) (hc : 0 < c) (hx : 0 < x) (hxy : x < y)
    (ha : Heating l x) (hb : Heating l y) (hl : 0 < l.length) (hk : (l.length:ℝ) ≤ n) :
    0 < sec c l x y ∧
    (score l x = c → sec c l x y ≤ 1) ∧
    (score l y = c → 2/n ≤ sec c l x y) := by
  obtain ⟨hp,_,hm⟩ := score_comparison hb hl hn hk
  obtain ⟨hu,hv⟩ := sec_between hc hx hxy ha hb
  refine ⟨(div_pos hp hc).trans_le hu, ?_, ?_⟩
  · intro h
    exact hv.trans ((div_le_one hc).mpr ((score_comparison ha hl hn hk).2.1.trans_eq h))
  · intro h
    rw [h] at hm
    exact le_trans ((div_le_div_iff₀ (show 0 < n by linarith) hc).mpr
      (by linarith only [hm])) hu

def refinedBound (n : ℝ) := (1-2/n)*innerBound n

theorem discount_nonneg (hn : 2 ≤ n) : 0 ≤ 1-2/n :=
  sub_nonneg.mpr ((div_le_one (by linarith : 0 < n)).mpr hn)

/-- Retain the donor contribution before using the cubic bound. -/
theorem pair_refined (hn : 2 ≤ n) {d r D R m M : ℝ} (hd : 2/n ≤ d) (hr : r ≤ 1)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (h1 : r^3 ≤ 8*m*R) (h2 : m ≤ M)
    (h3 : M ≤ (kappa*n+1)*D^2) : r-d ≤ refinedBound n*(D+R) := by
  have h0 : 0 ≤ 2/n := div_nonneg (by norm_num) (by linarith)
  have hi := pair_inner hn (d:=0) le_rfl hD hR h1 h2 h3
  unfold refinedBound
  linarith only [mul_le_mul_of_nonneg_left hi (discount_nonneg hn),
    mul_le_mul_of_nonneg_left hr h0,hd]

/-- Uniform comparison for short trains where the unconstrained
maximizer of the rational majorant lies beyond the physical secant cap. -/
def shortBound (n : ℝ) := 4*sigma*(n-2)/(n+18*sigma)

theorem short_spec (hn : 2 ≤ n) (hs : n ≤ 4+18*sigma) :
    0 ≤ shortBound n ∧ shortBound n ≤ 2*sigma ∧
    shortBound n*(n+18*sigma) = 4*sigma*(n-2) := by
  have h0 : 0 < n := by linarith
  have hp := sigma_pos
  have hd : 0 < n+18*sigma := by positivity
  unfold shortBound
  exact ⟨div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn)) hd.le,
    (div_le_iff₀ hd).mpr (by linarith only [mul_le_mul_of_nonneg_left hs hp.le]),
    div_mul_cancel₀ _ hd.ne'⟩

theorem pair_short (hn : 2 ≤ n) (hs : n ≤ 4+18*sigma)
    {d r D R : ℝ} (hd : 2/n ≤ d) (hr : r ≤ 1)
    (hD : 9 ≤ 2*n*D) (hR : r^2 ≤ 4*sigma*R) : r-d ≤ shortBound n*(D+R) := by
  obtain ⟨hm,hM,he⟩ := short_spec hn hs
  have hp := sigma_pos
  have h0 : 0 < n := by linarith
  have hy := (div_le_iff₀ h0).mp hd
  have hu : 4*sigma*(r-1) ≤ shortBound n*(r^2-1) := by
    linarith only [mul_nonneg hm (sq_nonneg (r-1)),
      mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hr)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*sigma*n by positivity)
  linarith only [he,mul_le_mul_of_nonneg_left hy hp.le,mul_le_mul_of_nonneg_left hu h0.le,
    mul_le_mul_of_nonneg_left hD (mul_nonneg hp.le hm),
    mul_le_mul_of_nonneg_left hR (mul_nonneg hm h0.le)]

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {L : ι → List Stage} {X Y : ι → ℝ} {b : ι → List Tube}

theorem finite_inner_refined (h : Nominal L X n c) (g : Compare L X Y)
    (ho : Ordered L X Y) :
    (total L Y-total L X)/total L X ≤ refinedBound n := by
  have hm := mul_nonneg (discount_nonneg h.n_min) (inner_spec h.n_min).1.le
  have he : total L Y ≤ (1+refinedBound n)*total L X := by
    apply network_of_pairs h g hm
    intro i j hi hj
    have hc := h.c_pos
    have hd := (sec_bounds h.n_min hc (g.pos i) hi (g.hot i) (h.hot i)
      (h.nonempty i) (h.length i)).2.2 (h.equal i)
    have hr := (sec_bounds h.n_min hc (h.pos j) hj (h.hot j) (g.hot j)
      (h.nonempty j) (h.length j)).2.1 (h.equal j)
    have h1 := (receiver_physical hc (h.pos j) hj (h.hot j) (g.hot j)
      (h.nonempty j) (h.equal j)).2
    have h3 := (donor_physical hc (g.pos i) hi (g.hot i) (h.hot i)
      (h.length i) (h.equal i)).2
    exact pair_refined h.n_min hd hr
      (div_pos (heat_pos (h.pos i) (h.hot i) (h.nonempty i)) (mul_pos (sub_pos.mpr hi) hc)).le
      (div_pos (heat_pos (h.pos j) (h.hot j) (h.nonempty j)) (mul_pos (sub_pos.mpr hj) hc)).le
      h1 (div_le_div_of_nonneg_right (ho i j hi hj) hc.le) h3
  rw [div_le_iff₀ (total_pos h)]
  linarith only [he]

theorem finite_short_gain (h : Nominal L X n c) (g : Compare L X Y) (hs : n ≤ 4+18*sigma) :
    (total L Y-total L X)/total L X ≤ shortBound n := by
  have he : total L Y ≤ (1+shortBound n)*total L X := by
    apply network_of_pairs h g (short_spec h.n_min hs).1
    intro i j hi hj
    have hc := h.c_pos
    have hd := (sec_bounds h.n_min hc (g.pos i) hi (g.hot i) (h.hot i)
      (h.nonempty i) (h.length i)).2.2 (h.equal i)
    have hr := (sec_bounds h.n_min hc (h.pos j) hj (h.hot j) (g.hot j)
      (h.nonempty j) (h.length j)).2.1 (h.equal j)
    exact pair_short h.n_min hs hd hr
      (donor_physical hc (g.pos i) hi (g.hot i) (h.hot i) (h.length i) (h.equal i)).1
      (receiver_physical hc (h.pos j) hj (h.hot j) (g.hot j) (h.nonempty j) (h.equal j)).1
  rw [div_le_iff₀ (total_pos h)]
  linarith only [he]

theorem attained_gain_refined (h : Nominal (model b) X n c)
    (hy : IsMaxOn (total (model b)) (domain b X) Y) (hf : Y ∈ domain b X) :
    (total (model b) Y-total (model b) X)/total (model b) X ≤
      min (anyBound n) ((1-2/n)*innerBound n) :=
  le_min (finite_gain h (admissible hf))
    (finite_inner_refined h (admissible hf) (attained_order hy hf))

end Gain
