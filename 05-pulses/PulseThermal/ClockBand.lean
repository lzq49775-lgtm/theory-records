import PulseThermal.ClockPoly
import PulseThermal.ClockRisk

/-! Transform the uniform error test at half duty to two polynomial
inequalities, then transfer it to arbitrary physical spectra with noise. -/

noncomputable section
namespace PulseThermal.Clock

def rule (a b c x y : ℝ) := a + b*(1-x) - c*(1-y)
def band (i j : ℕ) (a b c u : ℝ) := ∀ z ∈ UnitSeg,
  |1/(1+z^10) - rule a b c (z^i) (z^j)| ≤ u

variable {i j : ℕ} {a b c u e z : ℝ}

theorem tick_power (n : ℕ) (hz : 0 ≤ z) : (z^20)^(ticks n) = z^n := by
  rw [← Real.rpow_natCast_mul hz,show ((20:ℕ):ℝ)*ticks n = (n:ℝ) by
    norm_num [ticks]
    ring,Real.rpow_natCast]

theorem tick_peak (hz : z ∈ UnitSeg) : kernel (1/2) (z^20) = 1/(1+z^10) := by
  have hx : z^20 ∈ UnitSeg := ⟨pow_nonneg hz.1 _,pow_le_one₀ hz.1 hz.2⟩
  rw [Half.eval hx,← tick_power 10 hz.1,show ticks 10 = 1/2 by norm_num [ticks]]

theorem band.uniform (h : band i j a b c u) (μ : Law) :
    |μ.peak (1/2) - rule a b c (see i μ) (see j μ)| ≤ u := by
  let F := fun x : ℝ => kernel (1/2) x - rule a b c (x^ticks i) (x^ticks j)
  have E (x : ℝ) (hx : x ∈ UnitSeg) : |F x| ≤ u := by
    let z := x ^ (1/20:ℝ)
    have hz : z ∈ UnitSeg :=
      ⟨Real.rpow_nonneg hx.1 _,Real.rpow_le_one hx.1 hx.2 (by norm_num)⟩
    have he : z^20 = x := by
      unfold z
      rw [← Real.rpow_natCast,← Real.rpow_mul hx.1,show (1/20:ℝ)*((20:ℕ):ℝ) = 1 by norm_num,
        Real.rpow_one]
    have hu := h z hz
    rw [← tick_peak hz,← tick_power i hz.1,← tick_power j hz.1,he] at hu
    exact hu
  have l := μ.avg_mono (f := fun _ => -u) (g := F) fun x hx => (abs_le.mp (E x hx)).1
  have r := μ.avg_mono (f := F) (g := fun _ => u) fun x hx => (abs_le.mp (E x hx)).2
  have eq : μ.avg F = μ.peak (1/2)-rule a b c (see i μ) (see j μ) := by
    simp only [F,rule,Law.avg_add,Law.avg_sub,Law.avg_scale,Law.avg_const,
      Law.peak,see,Law.moment]
  rw [Law.avg_const,eq] at l r
  exact abs_le.mpr ⟨l,r⟩

theorem band.noisy (h : band i j a b c u) (hb : 0 ≤ b) (hc : 0 ≤ c) (e : ℝ) :
    safe i j e (u+(b+c)*e) (rule a b c) := by
  intro μ x y hμ
  obtain ⟨_,hx,hy⟩ := hμ
  rcases abs_le.mp hx with ⟨hx1,hx2⟩
  rcases abs_le.mp hy with ⟨hy1,hy2⟩
  rcases abs_le.mp (h.uniform μ) with ⟨hl,hr⟩
  rw [abs_le]
  unfold rule at hl hr ⊢
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left hx1 hb,mul_le_mul_of_nonneg_left hy2 hc]
  · linarith only [hr,mul_le_mul_of_nonneg_left hx2 hb,mul_le_mul_of_nonneg_left hy1 hc]

def side (j C L : ℕ) : Poly.Terms := [(0,L),(10,L),(j,C),(j+10,C)]
def core (i B : ℕ) : Poly.Terms := [(0,S),(i,B),(i+10,B)]

theorem certified {B C L H : ℕ} (hi : i ≤ 20) (hj : j ≤ 20)
    (hl : (L:ℝ) = (a+b-c-u)*S) (hh : (H:ℝ) = (a+b-c+u)*S)
    (hb : (B:ℝ) = b*S) (hc : (C:ℝ) = c*S)
    (lo : Poly.cover (side j C L) (core i B) 0 S)
    (up : Poly.cover (core i B) (side j C H) 0 S) : band i j a b c u := by
  intro x hx
  have es (V : ℕ) : ∀ t ∈ side j C V, t.1 ≤ 30 := by
    simp only [side,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl|rfl) <;> dsimp <;> omega
  have ec : ∀ t ∈ core i B, t.1 ≤ 30 := by
    simp only [core,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl|rfl) <;> dsimp <;> omega
  have h1 := Poly.interval (es L) ec lo hx
  have h2 := Poly.interval ec (es H) up hx
  simp only [side,core,Poly.eval,hl,hh,hb,hc,pow_add,pow_zero] at h1 h2
  have hx10 : (0:ℝ) < 1+x^10 := add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hx.1 _)
  rw [abs_le,rule]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hx10]
    apply le_of_mul_le_mul_left _ pos
    linarith only [h1]
  · rw [sub_le_iff_le_add,div_le_iff₀ hx10]
    apply le_of_mul_le_mul_left _ pos
    linarith only [h2]

end PulseThermal.Clock
