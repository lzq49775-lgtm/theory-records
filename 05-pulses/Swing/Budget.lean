import Swing.Recovery

/-! Incorporating fractional trigger uncertainty and additive readout
floors. A nonzero absolute instrument floor alone forbids a nontrivial
uniform relative guarantee over arbitrary scales. -/
noncomputable section
open Set
namespace PulseThermal.Swing

variable {s t e δ x y d r : ℝ}

theorem tangent (hy : 0 < y) (s t : ℝ) :
    y^s-y^t ≤ (t-s)*(y^s*(-Real.log y)) := by
  have h := Real.add_one_le_exp (Real.log y*(t-s))
  rw [← Real.rpow_def_of_pos hy] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hy.le s)
  rw [← Real.rpow_add hy,add_sub_cancel] at h'
  linarith only [h']

theorem secant (hy : y ∈ OpenUnit) (hs : 0 < s) (hst : s ≤ t) :
    step s y ≤ step t y ∧ s*step t y ≤ t*step s y := by
  have h := period hy
  refine ⟨sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge h.1 h.2.le hst) _,?_⟩
  have ha := tangent h.1 s 0
  rw [Real.rpow_zero] at ha
  unfold step
  linarith only [mul_le_mul_of_nonneg_left (tangent h.1 s t) hs.le,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hst)]

theorem step_nonneg (hy : y ∈ OpenUnit) (hs : 0 < s) : 0 ≤ step s y :=
  sub_nonneg.mpr (Real.rpow_le_one (period hy).1.le (period hy).2.le hs.le)

theorem timing (L : Net) (hs : 0 < s) (ht : 0 < t) (hδ : 0 ≤ δ)
    (h : |s-t| ≤ δ*t) :
    |response L (step s) - response L (step t)| ≤ δ * response L (step t) := by
  have hn := response_nonneg L (step t) (fun _ hu => step_nonneg hu ht)
  obtain ⟨ha,hb⟩ := abs_le.mp h
  rw [abs_le]
  rcases le_total s t with hst|hst
  · have h1 := response_mono L (f:=step s) (g:=step t) fun _ hy => (secant hy hs hst).1
    have h2 := response_mono L (f:=fun u => s*step t u) (g:=fun u => t*step s u)
      fun _ hy => (secant hy hs hst).2
    rw [response_mul,response_mul] at h2
    constructor
    · apply le_of_mul_le_mul_left _ ht
      linarith only [h2,mul_le_mul_of_nonneg_right ha hn]
    · linarith only [h1,mul_nonneg hδ hn]
  · have h1 := response_mono L (f:=step t) (g:=step s) fun _ hy => (secant hy ht hst).1
    have h2 := response_mono L (f:=fun u => t*step s u) (g:=fun u => s*step t u)
      fun _ hy => (secant hy ht hst).2
    rw [response_mul,response_mul] at h2
    constructor
    · linarith only [h1,mul_nonneg hδ hn]
    · apply le_of_mul_le_mul_left _ ht
      linarith only [h2,mul_le_mul_of_nonneg_right hb hn]

theorem allowance {i : ℕ} (L : Net) (hi : 0 < i) (hs : 0 < s)
    (hδ : 0 ≤ δ) (ht : |s-(i:ℝ)/20| ≤ δ*((i:ℝ)/20)) (he : 0 ≤ e)
    (hx : |x-response L (step s)| ≤ e*response L (step s) + d) :
    |x-response L (tick i)| ≤ (e+δ+e*δ)*response L (tick i) + d := by
  have hz := timing L hs (show 0 < (i:ℝ)/20 by positivity) hδ ht
  rw [response_ext L (f:=step (i/20)) (g:=tick i) (fun _ hu => tick_eq i hu)] at hz
  obtain ⟨ha,hb⟩ := abs_le.mp hz
  obtain ⟨hc,hd⟩ := abs_le.mp hx
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,mul_le_mul_of_nonneg_left hb he]

theorem absolute_floor {E : ℝ → ℝ → ℝ} (i j : ℕ) (hd : 0 < d)
    (h : ∀ L x y, 0 < response L wave → |x-response L (tick i)| ≤ d →
      |y-response L (tick j)| ≤ d → |E x y-response L wave| ≤ r*response L wave) :
    1 ≤ r := by
  have hs (m : ℝ) (hm : 0 < m) (hmd : m ≤ d) :
      |E 0 0 - m*wave (1/2)| ≤ r*(m*wave (1/2)) := by
    have hy : (1/2:ℝ) ∈ OpenUnit := by constructor <;> norm_num
    let A := single (1/2) m hy hm.le
    have hn (k : ℕ) : |0-response A (tick k)| ≤ d := by
      rw [show A=single (1/2) m hy hm.le from rfl,response_single,zero_sub,abs_neg,
          abs_of_nonneg (mul_nonneg hm.le (tick_nonneg k hy))]
      have hlo : tick k (1/2) ≤ 1 := sub_le_self _ (pow_nonneg hy.1.le _)
      exact (mul_le_of_le_one_right hm.le hlo).trans hmd
    simpa only [A,response_single] using h A 0 0
      (by simpa only [A,response_single] using mul_pos hm (wave_pos hy)) (hn i) (hn j)
  have hw := wave_pos (show (1/2:ℝ) ∈ OpenUnit by constructor <;> norm_num)
  have hm := (abs_le.mp (hs d hd le_rfl)).1
  by_contra! hr
  have hE : 0 < E 0 0 := by
    linarith only [hm,mul_pos (sub_pos.mpr hr) (mul_pos hd hw)]
  let m := min d (E 0 0/(4*wave (1/2)))
  have hpos : 0 < m := lt_min hd (by positivity)
  have h1 := (abs_le.mp (hs m hpos (min_le_left ..))).2
  have h2 := (le_div_iff₀ (by positivity : 0 < 4*wave (1/2))).mp
    (show m ≤ E 0 0/(4*wave (1/2)) from min_le_right ..)
  linarith only [h1,h2,mul_pos (sub_pos.mpr hr) (mul_pos hpos hw),hE]

end PulseThermal.Swing
