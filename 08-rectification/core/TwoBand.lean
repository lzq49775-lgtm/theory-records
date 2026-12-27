import Pairs

/-! A sharp two-band comparison for the two normalized extreme laws.
All intermediate two-band laws can be replaced by parallel copies of
the extremes, after the change of temperature coordinate described in
the text. Label B coincides with A in this module. -/
namespace Diode.TwoBand
noncomputable section
open Material

abbrev K (a d : ℝ) := law a a (d-1)
def H (a b d : ℝ) := (a+d*b)/(a+b)
def J (a b d : ℝ) := d*(a+b)/(a+d*b)

variable {a b d : ℝ}

private theorem increments (hd : 1 ≤ d) {x y : ℝ} (h : x ≤ y) :
    y-x ≤ K a d C y - K a d C x ∧ K a d C y - K a d C x ≤ d*(y-x) := by
  have t : hp a y - hp a x ≤ y-x := by
    rcases le_total y a with u|u
    · rw [hp_low u, hp_low (h.trans u)]; linarith
    · rw [hp_high u]
      have : x-a ≤ hp a x := le_max_left _ _
      linarith
  simp only [K, law]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hp_mono a h) (sub_nonneg.mpr hd)]
  · linarith only [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hd)]

theorem upper {V : Type} {lo hi : V} {u v : V → ℝ} {es : List (Bond V)} {f r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 1 ≤ d)
    (net : Device (K a d) (a+b) lo hi u v es f r) :
    f ≤ min (H a b d) (J a b d)*r := by
  have dp := lt_of_lt_of_le zero_lt_one hd
  have mass : K a d C (a+b) - K a d C 0 = a+d*b := by
    simp only [K,law,hp_low ha.le,hp_high (show a ≤ a+b by linarith)]
    ring
  have h₁ : f ≤ H a b d * r := by
    apply net.envelope (K a d C) (fun x => x) (by unfold H; positivity)
      monotone_id (by dsimp; linarith)
    · rw [mass,sub_zero]
      exact (div_mul_cancel₀ _ (by positivity : a+b ≠ 0)).symm
    · intro e _
      refine ⟨1,zero_lt_one,?_⟩
      intro x y xy
      have u' := (increments (a:=a) hd xy).1
      cases e.m with
      | A => exact ⟨by simp [K,law], by simpa only [K,law,one_mul] using u'⟩
      | B => simpa [K,law,ramp] using u'
      | C => exact ⟨by simpa using u', by rw [one_mul]⟩
  have h₂ : f ≤ J a b d * r := by
    apply net.envelope (fun x => d*x) (K a d C) (by unfold J; positivity)
      (law_strict le_rfl (sub_nonneg.mpr hd) C).monotone (by rw [mass]; positivity)
    · rw [mass,mul_zero,sub_zero]
      exact (div_mul_cancel₀ _ (by positivity : a+d*b ≠ 0)).symm
    · intro e _
      cases e.m with
      | A =>
        refine ⟨d,dp,?_⟩
        intro x y xy
        exact ⟨(increments hd xy).2,by simp [K,law,mul_sub]⟩
      | B =>
        refine ⟨d,dp,?_⟩
        intro x y xy
        simpa [K,law,ramp,← mul_sub] using (increments (a:=a) hd xy).2
      | C =>
        refine ⟨1,zero_lt_one,?_⟩
        intro x y xy
        exact ⟨by rw [one_mul],by rw [one_mul,← mul_sub]; exact (increments hd xy).2⟩
  rcases le_total (H a b d) (J a b d) with t|t
  · rw [min_eq_left t]; exact h₁
  · rw [min_eq_right t]; exact h₂

private theorem low (ha : 0 < a) (hb : 0 < b) (h : d*b^2 ≤ a^2) :
    SP (K a d) 0 (a+b) (a+b) 0 (H a b d) 1 := by
  have hj : H a b d*b ≤ a := by
    unfold H
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < a+b)]
    linarith only [h]
  have hh : H a b d*(a+b) = a+d*b := div_mul_cancel₀ _ (by positivity)
  apply SP.series (t := H a b d * b) (z := a)
  · convert SP.link (K := K a d) A (1/b) (by positivity) 0 (H a b d*b) (a+b) a
      using 1 <;> simp only [K,law] <;> field_simp
  · convert SP.link (K := K a d) C (1/a) (by positivity) (H a b d*b) (a+b) a 0
      using 1 <;> simp only [K,law,hp_low hj,hp_high (show a ≤ a+b by linarith),
        hp_low (le_refl a),hp_low ha.le] <;> field_simp
    linarith only [hh]

private theorem high (ha : 0 < a) (hb : 0 < b) (hd : 1 ≤ d) (h : a^2 ≤ d*b^2) :
    SP (K a d) 0 (a+b) (a+b) 0 (J a b d) 1 := by
  have dp := lt_of_lt_of_le zero_lt_one hd
  have jp : 0 < J a b d := by unfold J; positivity
  have h₀ : a ≤ a+b-a/J a b d := by
    have h₁ : a/J a b d ≤ b := by
      rw [div_le_iff₀ jp]
      unfold J
      rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < a+d*b)]
      linarith only [h]
    linarith
  have hh : J a b d*(a+d*b) = d*(a+b) := div_mul_cancel₀ _ (by positivity)
  apply SP.series (t := a) (z := a+b-a/J a b d)
  · convert SP.link (K := K a d) A (J a b d/a) (by positivity) 0 a (a+b) (a+b-a/J a b d)
      using 1 <;> simp only [K,law] <;> field_simp
  · have t : K a d C (a+b-a/J a b d) - K a d C 0 = d*b/J a b d := by
      simp only [K,law,hp_high h₀,hp_low ha.le]
      field_simp
      linarith only [hh]
    have q : K a d C (a+b) - K a d C a = d*b := by
      simp only [K,law,hp_high (show a ≤ a+b by linarith), hp_low (le_refl a)]
      ring
    convert SP.link (K := K a d) C (J a b d/(d*b)) (by positivity) a (a+b) (a+b-a/J a b d) 0
      using 1 <;> simp only [t,q] <;> field_simp

theorem attained (ha : 0 < a) (hb : 0 < b) (hd : 1 ≤ d) :
    SP (K a d) 0 (a+b) (a+b) 0 (min (H a b d) (J a b d)) 1 := by
  have dp := lt_of_lt_of_le zero_lt_one hd
  rcases le_total (d*b^2) (a^2) with t|t
  · rw [min_eq_left]
    · exact low ha hb t
    · unfold H J
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hd)]
  · rw [min_eq_right]
    · exact high ha hb hd t
    · unfold H J
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr hd)]

end
end Diode.TwoBand

