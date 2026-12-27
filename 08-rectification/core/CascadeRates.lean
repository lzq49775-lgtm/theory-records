import CascadeBand

/-!
Inequalities for the outer links of one pair of shortcuts.
The two opposite geometric trends allow both a high and a low rate.
-/
namespace Diode.Cascade
noncomputable section
open Ports Material

def target (t : ℝ) := t^2/8
def push (t : ℝ) := t^2*(t-3)
def draw (t : ℝ) := 8*(t-3)
def bulk (t : ℝ) := (t-2)*(t^2-8)
def back (t : ℝ) := t^2-8
def pass (t : ℝ) := (t-4)^2

theorem budgets {t : ℝ} (ht : 16 ≤ t) :
    0 < back t ∧ 0 < draw t ∧ 0 < pass t ∧ bulk t = pass t+push t ∧
    back t = pass t+draw t ∧ bulk t/back t=t-2 ∧ push t/draw t=target t := by
  have u : 0 < t^2-8 := by nlinarith
  have v : 0 < t-3 := by linarith
  unfold back draw pass bulk push target
  refine ⟨u,by positivity,pow_pos (by linarith : 0 < t-4) _,by ring,by ring,?_,?_⟩
  · exact mul_div_cancel_right₀ _ u.ne'
  · field_simp; ring

def P (t L c : ℝ) : Pt := (c-4*t,L-(c-4))
def M (t L c : ℝ) : Pt := (c+4*t,L-(c+4))
def W (t L c : ℝ) : Pt := (c+2*t,L-c)
def Z (t L c : ℝ) : Pt := (c-3*t,L-c)
def J (t c : ℝ) : Pt := (c-2*t,c)
def low (K : ℝ → ℝ) (a b : Pt) (v : ℝ) :=
  K b.1-K a.1 ≤ v*(K a.2-K b.2)
def high (K : ℝ → ℝ) (a b : Pt) (v : ℝ) :=
  v*(K a.2-K b.2) ≤ K b.1-K a.1

variable {t L c q l r : ℝ} {K : ℝ → ℝ}

theorem Band.current (h : Band t L c q l r K) (ht : 16 ≤ t) :
    K c = l*h.B ∧ K (L-c) = (l+r)*(h.B+h.E)-r*h.B := by
  have u := h.pre 0 le_rfl (positive ht).2.1.le
  have v := h.upper 0 le_rfl (positive ht).2.1.le
  simp only [mul_zero,sub_zero] at u v
  exact ⟨u,v⟩

private theorem facts (ht : 16 ≤ t) (h : slopes t l r) :
    0 < l ∧ 0 < r ∧ l ≤ t*r ∧ r ≤ t*l ∧
    target t*r ≤ 2*t*t^2*l ∧ 2*t+2 ≤ target t + 2 ∧ 1 ≤ target t := by
  unfold target
  obtain ⟨u,hu,eq⟩ : ∃ u : ℝ, 0 ≤ u ∧ t=16+u := ⟨t-16,by linarith,by ring⟩
  rcases h with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rw [hl,hr,eq] <;>
    refine ⟨by positivity,by positivity,?_,?_,?_,?_,?_⟩ <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem Band.large (h : Band t L c (g t) l r K) (ht : 16 ≤ t) (hs : slopes t l r) :
    high K (O L) (W t L c) (target t) ∧ low K (Z t L c) (J t c) (target t) ∧
    high K (J t c) (H L) (target t) := by
  obtain ⟨ht₀,hw,_,_,h₀⟩ := positive ht
  obtain ⟨hl,hr,_,_,hp,_,hD⟩ := facts ht hs
  have h₁ := h.current ht
  have h₂ := h.post (2*t) (by linarith) (by linarith)
  have h₃ := h.pre (3*t) (by linarith) (by linarith)
  have h₄ := h.pre (2*t) (by linarith) (by linarith)
  have du := h.rising rfl
  have b := h.hB
  have e := h.hE
  have z := h.hz
  have w := h.hw
  have we : 1 ≤ width t := by linarith
  have te : target t*h.B ≤ h.E := calc
    _ ≤ t^2*h.B := mul_le_mul_of_nonneg_right (by unfold target;nlinarith) b.le
    _ ≤ h.w := du
    _ ≤ width t*h.w := le_mul_of_one_le_left w.le we
    _ ≤ _ := h.next
  have f : t*h.z ≤ h.E := calc
    _ ≤ width t*h.z := mul_le_mul_of_nonneg_right (by linarith) z.le
    _ ≤ h.B := h.previous
    _ ≤ target t*h.B := le_mul_of_one_le_left b.le hD
    _ ≤ _ := te
  simp only [high,low,O,W,Z,J,H,h.zero,h.full,h₁.1,h₁.2,h₂,h₃,h₄]
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hp b.le,
      mul_le_mul_of_nonneg_left du (by positivity : 0 ≤ 2*t*l),mul_pos hl b]
  · linarith only [mul_le_mul_of_nonneg_left f hl.le,
      le_mul_of_one_le_left (mul_pos (add_pos hl hr) e).le hD,mul_pos hr e]
  · linarith only [mul_le_mul_of_nonneg_left te hl.le,mul_pos hr e,mul_pos hr b,
      (by positivity : 0 < l*h.z*(2*t))]

theorem Band.small (h : Band t L c (1/g t) l r K) (ht : 16 ≤ t) (hs : slopes t l r) :
    low K (O L) (W t L c) (target t) ∧ high K (Z t L c) (J t c) (target t) ∧
    low K (J t c) (H L) (target t) := by
  obtain ⟨ht₀,hw,_,_,h₀⟩ := positive ht
  obtain ⟨hl,hr,_,_,_,_,hD⟩ := facts ht hs
  have h₁ := h.current ht
  have h₂ := h.post (2*t) (by linarith) (by linarith)
  have h₃ := h.pre (3*t) (by linarith) (by linarith)
  have h₄ := h.pre (2*t) (by linarith) (by linarith)
  have dv := h.falling rfl
  have b := h.hB
  have e := h.hE
  have z := h.hz
  have w := h.hw
  have a : t*h.E ≤ h.B := calc
    _ ≤ t^2*h.E := mul_le_mul_of_nonneg_right (by nlinarith) e.le
    _ ≤ h.z := dv
    _ ≤ width t*h.z := le_mul_of_one_le_left z.le (by linarith)
    _ ≤ _ := h.previous
  have f : 2*t*h.w ≤ h.B := calc
    _ ≤ width t*h.w := mul_le_mul_of_nonneg_right (by linarith) w.le
    _ ≤ _ := h.next
    _ ≤ t*h.E := le_mul_of_one_le_left e.le (by linarith)
    _ ≤ _ := a
  have k : 2*t*h.z ≤ h.B := le_trans
    (mul_le_mul_of_nonneg_right (by linarith : 2*t ≤ width t) z.le) h.previous
  have v := (hs.bound ht).2.2.2.2.2
  have u := (hs.bound ht).2.2.2.2.1
  have j : t+3 ≤ target t := by unfold target;nlinarith
  simp only [high,low,O,W,Z,J,H,h.zero,h.full,h₁.1,h₁.2,h₂,h₃,h₄]
  refine ⟨?_,?_,?_⟩
  · have m : 2*t ≤ target t := by unfold target;nlinarith
    linarith only [mul_le_mul_of_nonneg_left f hl.le,mul_le_mul_of_nonneg_right u b.le,
      mul_le_mul_of_nonneg_right m (mul_pos hr b).le]
  · unfold target
    have hsub : 0 < t-1 := by linarith
    linarith only [mul_le_mul_of_nonneg_left dv (mul_pos ht₀ hl).le,
      mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ t^2*h.E),
      (by positivity : 0 < (t-1)*t^2*l*h.E), (by positivity : 0 < t^2*l*h.E)]
  · linarith only [mul_le_mul_of_nonneg_left k hl.le,mul_le_mul_of_nonneg_right v b.le,
      mul_le_mul_of_nonneg_right v e.le,mul_le_mul_of_nonneg_left a hl.le,
      mul_le_mul_of_nonneg_left (show h.E ≤ h.B by nlinarith only [a,ht,e]) hl.le,
      mul_le_mul_of_nonneg_right j (mul_pos hl b).le]

end
end Diode.Cascade

