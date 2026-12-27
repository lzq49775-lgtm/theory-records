import Network
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-! Composition of two-field inequalities. A strip boundary is cut on the
straight segment in *primitive* coordinates, not in temperature coordinates. -/

namespace Diode.Aux
noncomputable section

abbrev Pair := ℝ × ℝ
abbrev Field := ℝ → ℝ → Pair

def sec (K : ℝ → ℝ) (W : Field) (x y X Y : ℝ) : Prop :=
  (K X - K x) * ((W X Y).1 - (W x y).1) +
  (K Y - K y) * ((W X Y).2 - (W x y).2) ≤ 0

def Safe (K : ℝ → ℝ) (W : Field) (a b c d : ℝ) : Prop :=
  ∀ ⦃x y X Y : ℝ⦄, a ≤ x → x ≤ b → c ≤ y → y ≤ d →
    a ≤ X → X ≤ b → c ≤ Y → Y ≤ d → sec K W x y X Y

variable {K : ℝ → ℝ} {W P Q : Field} {a b c d e x y X Y : ℝ}

theorem continuous_law (a d q : ℝ) (m : Material) : Continuous (law a d q m) := by
  have hp (t : ℝ) : Continuous (hp t) :=
    (continuous_id.sub continuous_const).max continuous_const
  cases m with
  | A => exact continuous_id
  | B => exact continuous_id.add (continuous_const.mul ((hp a).sub (hp d)))
  | C => exact continuous_id.add (continuous_const.mul (hp a))

theorem rev (h : sec K W x y X Y) : sec K W X Y x y := by
  unfold sec at *
  linarith only [h]

theorem join {m z w : ℝ} (h₁ : sec K W x y z w) (h₂ : sec K W z w X Y)
    (hm : 0 < m) (hn : m < 1) (hx : K z - K x = m * (K X - K x))
    (hy : K w - K y = m * (K Y - K y)) : sec K W x y X Y := by
  unfold sec at *
  have h₃ : K X - K z = (1-m) * (K X - K x) := by linarith only [hx]
  have h₄ : K Y - K w = (1-m) * (K Y - K y) := by linarith only [hy]
  rw [h₃,h₄, mul_assoc, mul_assoc, ← mul_add] at h₂
  rw [hx,hy, mul_assoc, mul_assoc, ← mul_add] at h₁
  have h₅ := nonpos_of_mul_nonpos_right h₁ hm
  have h₆ := nonpos_of_mul_nonpos_right h₂ (sub_pos.mpr hn)
  linarith only [h₅,h₆]

private theorem interior (hk : StrictMono K) (hc : Continuous K)
    (hy : c ≤ y) (hy' : y ≤ d) (hY : c ≤ Y) (hY' : Y ≤ d)
    {m : ℝ} (hm : 0 < m) (hn : m < 1) :
    ∃ w, c ≤ w ∧ w ≤ d ∧ K w - K y = m * (K Y - K y) := by
  let q := (1-m) * K y + m * K Y
  have hq : q ∈ Set.Icc (K c) (K d) := by
    constructor
    · dsimp [q]
      linarith only [mul_le_mul_of_nonneg_left (hk.monotone hy) (sub_nonneg.mpr hn.le),
        mul_le_mul_of_nonneg_left (hk.monotone hY) hm.le]
    · dsimp [q]
      linarith only [mul_le_mul_of_nonneg_left (hk.monotone hy') (sub_nonneg.mpr hn.le),
        mul_le_mul_of_nonneg_left (hk.monotone hY') hm.le]
  obtain ⟨w,hw,r⟩ := intermediate_value_Icc (hy.trans hy') hc.continuousOn hq
  exact ⟨w,hw.1,hw.2,by rw [r]; unfold q; ring⟩

private theorem glue_mixed (hk : StrictMono K) (hc : Continuous K)
    (l : Safe K W a e c d) (r : Safe K W e b c d)
    (hx : a ≤ x) (hxe : x < e) (hy : c ≤ y) (hy' : y ≤ d)
    (hX : e < X) (hX' : X ≤ b) (hY : c ≤ Y) (hY' : Y ≤ d) :
    sec K W x y X Y := by
  have hpos := sub_pos.mpr (hk (hxe.trans hX))
  let m := (K e - K x) / (K X - K x)
  have hm : 0 < m := div_pos (sub_pos.mpr (hk hxe)) hpos
  have hn : m < 1 := (div_lt_one hpos).mpr (sub_lt_sub_right (hk hX) _)
  obtain ⟨w,hw,hw',hwc⟩ := interior hk hc hy hy' hY hY' hm hn
  exact join (l hx hxe.le hy hy' (hx.trans hxe.le) le_rfl hw hw')
    (r le_rfl (hX.le.trans hX') hw hw' hX.le hX' hY hY') hm hn
    (div_mul_cancel₀ _ hpos.ne').symm hwc

theorem safe_glue (hk : StrictMono K) (hc : Continuous K)
    (l : Safe K W a e c d) (r : Safe K W e b c d) :
    Safe K W a b c d := by
  intro i j I J hi hi' hj hj' hI hI' hJ hJ'
  rcases lt_trichotomy i e with h | h | h
  · rcases le_or_gt I e with g | g
    · exact l hi h.le hj hj' hI g hJ hJ'
    · exact glue_mixed hk hc l r hi h hj hj' g hI' hJ hJ'
  · rcases le_total I e with g | g
    · exact l hi h.le hj hj' hI g hJ hJ'
    · exact r h.ge hi' hj hj' g hI' hJ hJ'
  · rcases le_or_gt e I with g | g
    · exact r h.le hi' hj hj' g hI' hJ hJ'
    · exact rev (glue_mixed hk hc l r hI g hJ hJ' h hi' hj hj')

theorem Safe.congr (s : Safe K P a b c d)
    (he : ∀ x y, a ≤ x → x ≤ b → c ≤ y → y ≤ d → W x y = P x y) :
    Safe K W a b c d := by
  intro i j I J hi hi' hj hj' hI hI' hJ hJ'
  unfold sec
  rw [he i j hi hi' hj hj', he I J hI hI' hJ hJ']
  exact s hi hi' hj hj' hI hI' hJ hJ'

def switch (U : Field) : Field := fun x y => (U y x).swap

theorem Safe.switching (s : Safe K W a b c d) : Safe K (switch W) c d a b := by
  intro i j I J hi hi' hj hj' hI hI' hJ hJ'
  have t := s hj hj' hi hi' hJ hJ' hI hI'
  simpa only [sec, switch, Prod.fst_swap, Prod.snd_swap, add_comm] using t

theorem safe_stack (hk : StrictMono K) (hc : Continuous K)
    (l : Safe K W a b c e) (r : Safe K W a b e d) :
    Safe K W a b c d :=
  (safe_glue hk hc l.switching r.switching).switching

end
end Diode.Aux

