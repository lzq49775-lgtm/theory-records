import PulseThermal.Half
import PulseThermal.Search

/-! A fixed first measurement at 3/7 of a period. An affine formula has
a certified uniform error for every half-duty positive relaxation law.
All rational evaluations are reduced by the kernel. -/

noncomputable section
open Set
namespace PulseThermal.Sampling

/-- Three small enclosures and the absence of five alternating values
suffice to bound the whole interval. -/
theorem enclose {f : ℝ → ℝ} {E l a r s b t u c v : ℝ}
    (no : ∀ ⦃j k m n z : ℝ⦄, 0 ≤ j → j < k → k < m → m < n → n < z → z ≤ 1 →
      f k ≤ f j → f k ≤ f m → f n ≤ f m → f n ≤ f z → False)
    (hl : 0 < l) (hla : l < a) (har : a < r) (hrs : r < s) (hsb : s < b)
    (hbt : b < t) (htu : t < u) (huc : u < c) (hcv : c < v) (hv : v < 1)
    (h0 : -E ≤ f 0) (h1 : -E ≤ f 1)
    (hA : ∀ x ∈ Icc l r, |f x| ≤ E)
    (hB : ∀ x ∈ Icc s t, |f x| ≤ E)
    (hC : ∀ x ∈ Icc u v, |f x| ≤ E)
    (hL : f l ≤ f a) (hR : f r ≤ f a) (hS : f b ≤ f s) (hT : f b ≤ f t)
    (hU : f u ≤ f c) (hV : f v ≤ f c) (hab : f b ≤ f a) (hbc : f b ≤ f c) :
    ∀ x ∈ UnitSeg, |f x| ≤ E := by
  intro x hx
  have ha0 := hl.trans hla
  have ab := har.trans (hrs.trans hsb)
  have bc := hbt.trans (htu.trans huc)
  have c1 := hcv.trans hv
  have leL := (abs_le.mp (hA _ (left_mem_Icc.mpr (hla.trans har).le))).2
  have leR := (abs_le.mp (hA _ (right_mem_Icc.mpr (hla.trans har).le))).2
  have leS := (abs_le.mp (hB _ (left_mem_Icc.mpr (hsb.trans hbt).le))).1
  have leT := (abs_le.mp (hB _ (right_mem_Icc.mpr (hsb.trans hbt).le))).1
  have leU := (abs_le.mp (hC _ (left_mem_Icc.mpr (huc.trans hcv).le))).2
  have leV := (abs_le.mp (hC _ (right_mem_Icc.mpr (huc.trans hcv).le))).2
  rcases lt_or_ge x l with h | h
  · refine abs_le.mpr ⟨?_, ?_⟩
    · rcases hx.1.eq_or_lt with e | e
      · rwa [← e]
      exact le_trans h0 (le_of_not_gt fun q =>
        no le_rfl e (h.trans hla) ab bc c1.le q.le
          (le_of_not_gt fun z => no hx.1 h hla ab bc c1.le
            (hL.trans z.le) hL hab hbc) hab hbc)
    · exact le_trans (le_of_not_gt fun q => no hx.1 h hla ab bc c1.le q.le hL hab hbc) leL
  rcases le_or_gt x r with e | e
  · exact hA x ⟨h,e⟩
  rcases lt_or_ge x s with j | j
  · refine abs_le.mpr ⟨?_, ?_⟩
    · exact leS.trans (le_of_not_gt fun q =>
        no ha0.le (har.trans e) j hsb bc c1.le
          (le_of_not_gt fun z => no ha0.le har e (j.trans hsb) bc c1.le
            hR (hR.trans z.le) (hab.trans z.le) hbc) q.le hS hbc)
    · exact le_trans (le_of_not_gt fun q =>
        no ha0.le har e (j.trans hsb) bc c1.le hR q.le
          (le_of_not_gt fun z => no ha0.le (har.trans e) j hsb bc c1.le
            (z.le.trans hab) (z.le.trans hS) hS hbc) hbc) leR
  rcases le_or_gt x t with k | k
  · exact hB x ⟨j,k⟩
  rcases lt_or_ge x u with i | i
  · refine abs_le.mpr ⟨?_, ?_⟩
    · exact leT.trans (le_of_not_gt fun q =>
        no ha0.le ab hbt k (i.trans huc) c1.le hab hT q.le
          (le_of_not_gt fun z => no ha0.le ab (hbt.trans k) i huc c1.le
            hab (hbc.trans z.le) (hU.trans z.le) hU))
    · exact le_trans (le_of_not_gt fun q =>
        no ha0.le ab (hbt.trans k) i huc c1.le hab
          (le_of_not_gt fun z => no ha0.le ab hbt k (i.trans huc) c1.le
            hab hT (z.le.trans hT) (z.le.trans hbc)) q.le hU) leU
  rcases le_or_gt x v with n | n
  · exact hC x ⟨i,n⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases hx.2.eq_or_lt with e' | e'
    · rwa [e']
    exact h1.trans (le_of_not_gt fun q =>
      no ha0.le ab bc (hcv.trans n) e' le_rfl hab hbc
        (le_of_not_gt fun z => no ha0.le ab bc hcv n hx.2 hab hbc hV (hV.trans z.le)) q.le)
  · exact le_trans (le_of_not_gt fun q => no ha0.le ab bc hcv n hx.2 hab hbc hV q.le) leV

def p : ℝ := 3/7
def A : ℝ := 1.002714058
def B : ℝ := 0.197583837
def C : ℝ := -0.697587551
def E : ℝ := 0.00271406
def err := residual p (1/2) 1 A B C

theorem in_unit : p ∈ OpenUnit := by unfold p; constructor <;> norm_num

theorem coordinate {z : ℝ} (hz : 0 ≤ z) :
    (z^14) ^ (1/2 : ℝ) = z^7 ∧ (z^14) ^ p = z^6 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz, ← Real.rpow_mul hz,
    show (↑(14:ℕ) : ℝ) * (1/2) = ↑(7:ℕ) by norm_num,
    show (↑(14:ℕ) : ℝ) * p = ↑(6:ℕ) by norm_num [p]]
  simp only [Real.rpow_natCast, and_self]

theorem eval {z : ℝ} (hz : z ∈ UnitSeg) (a b c : ℝ) :
    residual p (1/2) 1 a b c (z^14) = 1/(1+z^7) - (a + b*z^14 + c*z^6) := by
  have hu : z^14 ∈ UnitSeg := ⟨pow_nonneg hz.1 _, pow_le_one₀ hz.1 hz.2⟩
  rw [residual, one_mul, Half.eval hu, plane, (coordinate hz.1).1, (coordinate hz.1).2]

theorem box {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hl : -E ≤ 1/(1+b^7) - (A + B*b^14 + C*a^6))
    (hu : 1/(1+a^7) - (A + B*a^14 + C*b^6) ≤ E) :
    ∀ x ∈ Icc (a^14) (b^14), |err x| ≤ E := by
  intro x hx
  have h0 := (pow_nonneg ha 14).trans hx.1
  have hx' : x ∈ UnitSeg := ⟨h0,hx.2.trans (pow_le_one₀ hb0 hb)⟩
  have hlp := Real.rpow_le_rpow (pow_nonneg ha 14) hx.1 in_unit.1.le
  have hup := Real.rpow_le_rpow h0 hx.2 in_unit.1.le
  rw [(coordinate ha).2] at hlp
  rw [(coordinate hb0).2] at hup
  have hkp := Real.rpow_le_rpow (pow_nonneg ha 14) hx.1 Half.unit.1.le
  have hkq := Real.rpow_le_rpow h0 hx.2 Half.unit.1.le
  rw [(coordinate ha).1] at hkp
  rw [(coordinate hb0).1] at hkq
  have h1 := one_div_le_one_div_of_le (by positivity : 0 < 1+a^7) (add_le_add_left hkp 1)
  have h2 := one_div_le_one_div_of_le (by positivity : 0 < 1+x^(1/2 : ℝ)) (add_le_add_left hkq 1)
  rw [err, residual, one_mul, plane, Half.eval hx', abs_le]
  have hpB : 0 ≤ B := by norm_num [B]
  have hnC : C ≤ 0 := by norm_num [C]
  constructor
  · exact hl.trans (sub_le_sub h2 (add_le_add
      (add_le_add_left (mul_le_mul_of_nonneg_left hx.2 hpB) A)
      (mul_le_mul_of_nonpos_left hlp hnC)))
  · exact le_trans (sub_le_sub h1 (add_le_add
      (add_le_add_left (mul_le_mul_of_nonneg_left hx.1 hpB) A)
      (mul_le_mul_of_nonpos_left hup hnC))) hu

set_option maxHeartbeats 2400000 in
theorem pointwise : ∀ x ∈ UnitSeg, |err x| ≤ E := by
  let l : ℝ := 0.6392203451
  let a : ℝ := 0.6392203452
  let r : ℝ := 0.6392203453
  let s : ℝ := 0.8422504277
  let b : ℝ := 0.8422504278
  let t : ℝ := 0.8422504279
  let u : ℝ := 0.9598799342
  let c : ℝ := 0.9598799343
  let v : ℝ := 0.9598799344
  have first := box (a := l) (b := r) (by norm_num [l]) (by norm_num [r])
    (by norm_num [r]) (by norm_num [A,B,C,E,l,r]) (by norm_num [A,B,C,E,l,r])
  have second := box (a := s) (b := t) (by norm_num [s]) (by norm_num [t])
    (by norm_num [t]) (by norm_num [A,B,C,E,s,t]) (by norm_num [A,B,C,E,s,t])
  have third := box (a := u) (b := v) (by norm_num [u]) (by norm_num [v])
    (by norm_num [v]) (by norm_num [A,B,C,E,u,v]) (by norm_num [A,B,C,E,u,v])
  refine enclose (f := err) (a := a^14) (b := b^14) (c := c^14)
    (fun _ _ _ _ _ => no_alternating_residual in_unit Half.unit A B C)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ first second third ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [l]
  · norm_num [l,a]
  · norm_num [a,r]
  · norm_num [r,s]
  · norm_num [s,b]
  · norm_num [b,t]
  · norm_num [t,u]
  · norm_num [u,c]
  · norm_num [c,v]
  · norm_num [v]
  · rw [err, residual, kernel_zero Half.unit.1, plane, Real.zero_rpow in_unit.1.ne']
    norm_num [A,E]
  · rw [err, residual, kernel_one, plane, Real.one_rpow]
    norm_num [A,B,C,E]
  · rw [err, eval (z := l) (by constructor <;> norm_num [l]),
      eval (z := a) (by constructor <;> norm_num [a])]
    norm_num [A,B,C,l,a]
  · rw [err, eval (z := r) (by constructor <;> norm_num [r]),
      eval (z := a) (by constructor <;> norm_num [a])]
    norm_num [A,B,C,r,a]
  · rw [err, eval (z := b) (by constructor <;> norm_num [b]),
      eval (z := s) (by constructor <;> norm_num [s])]
    norm_num [A,B,C,b,s]
  · rw [err, eval (z := b) (by constructor <;> norm_num [b]),
      eval (z := t) (by constructor <;> norm_num [t])]
    norm_num [A,B,C,b,t]
  · rw [err, eval (z := u) (by constructor <;> norm_num [u]),
      eval (z := c) (by constructor <;> norm_num [c])]
    norm_num [A,B,C,u,c]
  · rw [err, eval (z := v) (by constructor <;> norm_num [v]),
      eval (z := c) (by constructor <;> norm_num [c])]
    norm_num [A,B,C,v,c]
  · rw [err, eval (z := b) (by constructor <;> norm_num [b]),
      eval (z := a) (by constructor <;> norm_num [a])]
    norm_num [A,B,C,b,a]
  · rw [err, eval (z := b) (by constructor <;> norm_num [b]),
      eval (z := c) (by constructor <;> norm_num [c])]
    norm_num [A,B,C,b,c]

def estimate (R X Y : ℝ) := 0.502710344*R + 0.697587551*X - 0.197583837*Y

theorem uniform (μ : Law) : |μ.peak (1/2) - (A + B*μ.mean + C*μ.moment p)| ≤ E := by
  have hl := μ.avg_mono (f := fun _ => -E) (g := err) (fun x hx => (abs_le.mp (pointwise x hx)).1)
  have hu := μ.avg_mono (f := err) (g := fun _ => E) (fun x hx => (abs_le.mp (pointwise x hx)).2)
  unfold err residual at hl hu
  rw [Law.avg_const, Law.avg_sub, Law.avg_scale, one_mul, Law.avg_plane] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

theorem engineering (μ : Law) {R X Y H : ℝ} (hr : 0 ≤ R) (hX : X = R*μ.step p)
    (hY : Y = R*μ.step 1) (hH : H = R*μ.peak (1/2)) :
    |H - estimate R X Y| ≤ E*R := by
  have he : H - estimate R X Y = (μ.peak (1/2) - (A + B*μ.mean + C*μ.moment p))*R := by
    rw [hX,hY,hH,Law.step_one,Law.step_eq,estimate,A,B,C]
    ring
  rw [he, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_right (uniform μ) hr

theorem with_errors (μ : Law) {R X Y H R' X' Y' eR eX eY : ℝ}
    (hr : 0 ≤ R) (hX : X = R*μ.step p) (hY : Y = R*μ.step 1) (hH : H = R*μ.peak (1/2))
    (dr : |R-R'| ≤ eR) (dx : |X-X'| ≤ eX) (dy : |Y-Y'| ≤ eY) :
    |H - estimate R' X' Y'| ≤ E*(R'+eR) +
      0.502710344*eR + 0.697587551*eX + 0.197583837*eY := by
  have h := engineering μ hr hX hY hH
  rw [abs_le, estimate, E] at h ⊢
  rw [abs_le] at dr dx dy
  constructor <;> linarith only [h.1,h.2,dr.1,dr.2,dx.1,dx.2,dy.1,dy.2]

end PulseThermal.Sampling
