import PulseThermal.RateBarrier
import PulseThermal.RateBoxes
import PulseThermal.RateScreen

/-! Quantitative growth away from the coalescent solution. The constant
is deliberately conservative. It is used only for the asymptotic order. -/
noncomputable section
open Set
namespace PulseThermal.Free

def margin : ℝ := Real.exp (-84)/1000000000

theorem margin_pos : 0 < margin := by unfold margin; positivity

variable {A B C p E l t r s u v a b c q δ x : ℝ}

theorem Located.probe (h : Located A B C p E l t r s)
    (hq : q ∈ Icc (0:ℝ) 4) (hd : 0 ≤ δ)
    (test : ∀ y ∈ UnitSeg, |kernel (1/2) y-plane u v a b c y| ≤ E+δ) :
    ∃ z ∈ Icc (0:ℝ) 21, shift4 u v b c p q z ≤ 1000000*δ := by
  let f := fun z => difference u v a b c A B C p z-δ*barrier z
  have lo {z : ℝ} (hz : 0 ≤ z) (hg : residual A B C p z = E)
      (hb : barrier z ≤ -1) : 0 ≤ f z := by
    unfold f difference
    unfold residual at hg
    linarith only [hg,(abs_le.mp (in_z test z hz)).2,mul_le_mul_of_nonneg_left hb hd]
  have hi {z : ℝ} (hz : 0 ≤ z) (hg : residual A B C p z = -E)
      (hb : 1 ≤ barrier z) : f z ≤ 0 := by
    unfold f difference
    unfold residual at hg
    linarith only [hg,(abs_le.mp (in_z test z hz)).1,mul_le_mul_of_nonneg_left hb hd]
  have ht := h.hl.trans h.lt
  have hr := ht.trans h.tr
  obtain ⟨z,hz,he⟩ := descend (shift_one.adjust quartic_one δ)
    (shift_two.adjust quartic_two δ) (shift_three.adjust quartic_three δ)
    ((shift_four (q := q)).adjust quartic_four δ) h.hl h.lt h.tr h.rs
    (hi le_rfl h.at0 (by norm_num [barrier]))
    (lo h.hl.le h.at1 (barrier_first h.first))
    (hi ht.le h.at2 (barrier_second h.next))
    (lo hr.le h.at3 (barrier_third h.third))
    (hi (hr.trans h.rs).le h.at4 (barrier_last h.last))
  have hz' : z ∈ Icc (0:ℝ) 21 := ⟨hz.1.le,hz.2.le.trans h.last.2⟩
  have hp : p ∈ UnitSeg := ⟨h.hp.le,h.window.2.trans (by norm_num)⟩
  have hh := mul_le_mul_of_nonneg_left (quartic_cap hz' hp hq) hd
  exact ⟨z,hz',by linarith only [he,hh]⟩

theorem component {w z k : ℝ} (hw : w ∈ Icc (1/4:ℝ) 4) (hz : z ∈ Icc (0:ℝ) 21)
    (hk : 0.005 ≤ k) :
    1000000*(margin*(p-w)^2) ≤ k*w*(p-w)^2*Real.exp (-w*z) := by
  have h1 : -84 ≤ -w*z := by
    linarith only [mul_le_mul hw.2 hz.2 hz.1 (by norm_num)]
  have h2 : 0.001 ≤ k*w := le_trans (by norm_num : (0.001:ℝ) ≤ 0.005*(1/4))
    (mul_le_mul hk hw.1 (by norm_num) (le_trans (by norm_num) hk))
  have h3 := mul_le_mul h2 (Real.exp_le_exp.mpr h1)
    (Real.exp_pos _).le (le_trans (by norm_num) h2)
  unfold margin
  linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg (p-w))]

theorem Located.growth (h : Located A B C p E l t r s)
    (hf : Framed u v b c) (hd : 0 ≤ δ)
    (test : ∀ y ∈ UnitSeg, |kernel (1/2) y-plane u v a b c y| ≤ E+δ) :
    margin*(p-u)^2 ≤ δ ∧ margin*(p-v)^2 ≤ δ := by
  have hu : u ∈ Icc (1/4:ℝ) 4 := ⟨hf.lo,hf.sep.le.trans hf.hi⟩
  have hv : v ∈ Icc (1/4:ℝ) 4 := ⟨hf.lo.trans hf.sep.le,hf.hi⟩
  constructor
  · obtain ⟨z,hz,he⟩ := h.probe ⟨(le_trans (by norm_num) hv.1),hv.2⟩ hd test
    have hh := component (p := p) hu hz hf.left
    unfold shift4 at he
    linarith only [he,hh]
  · obtain ⟨z,hz,he⟩ := h.probe ⟨(le_trans (by norm_num) hu.1),hu.2⟩ hd test
    have hh := component (p := p) hv hz hf.right
    unfold shift4 at he
    linarith only [he,hh]

theorem Located.gap (h : Located A B C p E l t r s)
    (hf : Framed u v b c) (hd : 0 ≤ δ)
    (test : ∀ y ∈ UnitSeg, |kernel (1/2) y-plane u v a b c y| ≤ E+δ) :
    margin/4*(v-u)^2 ≤ δ := by
  have he := h.growth hf hd test
  linarith only [he.1,he.2,mul_nonneg margin_pos.le (sq_nonneg (2*p-u-v))]

end PulseThermal.Free
