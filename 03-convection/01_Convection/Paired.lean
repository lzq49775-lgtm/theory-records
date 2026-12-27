import ConvectionBound.TwoWalls
import Mathlib.Data.Real.Sqrt

/-!
A two-wall Green-kernel comparison, and a finite-Rayleigh certificate.
No claim of formalizing the PDE, the PDE-to-Windows map or its integrals.
-/
noncomputable section
namespace Paired

open ConvectionBound Set

/-- On the first interval charge the two-wall cross term to one fixed product m. -/
theorem inner_pair {r a b m : ℝ} (hr : 0 ≤ r) (hl : r ≤ 1/2) (hp : a*b ≤ m) :
    r*(a+b)^2 - (r*a^2+(1-r)*b^2) ≤ 2*r*m := by
  linarith only [mul_nonneg hr (sub_nonneg.mpr hp),
    mul_nonneg (show 0 ≤ 1-2*r by linarith) (sq_nonneg b)]

def weight (x : ℝ) := 3/2-8/9*x^2

theorem weighted_pair {x a b : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3/4) :
    (1 + weight x)*a*b ≤ (5/4-x)*a^2 + (5/4+x)*b^2 := by
  have hh : 0 ≤ 9-16*x^2 := by nlinarith
  have hd : 0 ≤ 4*(5/4-x)*(5/4+x) - (1 + weight x)^2 := by
    unfold weight
    linarith only [mul_nonneg (sq_nonneg x) hh]
  apply le_of_mul_le_mul_left _ (show 0 < 4*(5/4-x) by linarith)
  linarith only [sq_nonneg (2*(5/4-x)*a-(1+weight x)*b),mul_nonneg hd (sq_nonneg b)]

/-- The central band pays back the entire cross term. -/
theorem middle_pair {h r a b m x : ℝ} (hh : 0 ≤ h) (hc : h ≤ 2/7)
    (hx : 0 ≤ x) (hu : x ≤ 3/4) (hr : r = h*(7/4-x)) (hp : m ≤ a*b) :
    h/2*(a+b)^2 - (r*a^2+(1-r)*b^2) ≤ -h*weight x*m := by
  have hw : 0 ≤ weight x := by unfold weight; nlinarith
  rw [hr]
  linarith only [mul_le_mul_of_nonneg_left (weighted_pair (a := a) (b := b) hx hu) hh,
    mul_le_mul_of_nonneg_left hp (mul_nonneg hh hw),
    mul_nonneg (show 0 ≤ 1-7*h/2 by linarith) (sq_nonneg b)]

theorem outer_pair {h r a b : ℝ} (hh : 0 ≤ h) (hr : h ≤ r) (hl : r ≤ 1/2) :
    h/2*(a+b)^2 ≤ r*a^2+(1-r)*b^2 := by
  linarith only [mul_nonneg hh (sq_nonneg (a-b)),mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg a),
    mul_nonneg (show 0 ≤ 1-r-h by linarith) (sq_nonneg b)]

def primitive (x : ℝ) := 3/2*x-8/27*x^3

theorem band_mass : primitive (3/4) - primitive 0 = 1 ∧
    ∀ x, HasDerivAt primitive (weight x) x := by
  refine ⟨by norm_num [primitive], ?_⟩
  intro x
  have u := hasDerivAt_id' x
  apply ((u.const_mul (3/2)).sub ((u.pow 3).const_mul (8/27))).congr_deriv
  unfold weight
  ring

/-- Exact positivity certificate in the capped regime, no decimal rounding. -/
theorem positive_poly {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ 5) :
    9/100*x^5*(x^2-1) < (x^3-5/3*(x^2-1))^2 := by
  let p := (x^3-5/3*(x^2-1))^2-9/100*x^5*(x^2-1)
  suffices 0 < p from sub_pos.mp this
  rcases le_total x (9/4) with h|h
  · let a := 9-4*x
    let b := 4*x-4
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; linarith
    have hc : 0 ≤ 14729216*a^7 + 87498752*a^6*b + 256869376*a^5*b^2 +
        454588160*a^4*b^3 + 426911360*a^3*b^4 + 157731136*a^2*b^5 +
        11434452*a*b^6 + 3798231*b^7 := by positivity
    unfold a b at hc
    unfold p
    linarith only [hc]
  · let a := 20-4*x
    let b := 4*x-9
    have ha : 0 ≤ a := by unfold a; linarith
    have hb : 0 ≤ b := by unfold b; linarith
    have hc : 0 ≤ 3798231*a^7 + 59924580*a^6*b + 1097199040*a^5*b^2 +
        8161132160*a^4*b^3 + 28090914560*a^3*b^4 + 47055655936*a^2*b^5 +
        34667405312*a*b^6 + 7004143616*b^7 := by positivity
    unfold a b at hc
    unfold p
    linarith only [hc]

def C10 : ℝ := k^3 * (9/2048)

theorem constants :
    0 < k ∧ 0 < C10 ∧ 1 < C10*(331/10)^4 ∧
    k*7/8*(331/10) ≤ 5/3 ∧ (k/8)^2/21*(331/10)^3 ≤ 9/100 ∧
    21*k/8*4116 < 625 ∧ (9/5:ℝ)^10 ≤ C10*150^4 ∧
    C10 < (246681/1000000:ℝ)^10 := by
  norm_num [C10, k]

/-- Finite-dimensional consequence of the polynomial certificate. -/
theorem cap_contradiction {x R y : ℝ} (hx : 1 ≤ x) (hu : x ≤ 5)
    (hr : 0 ≤ R) (hb : R ≤ 331/10*x^5)
    (hy : 21*y^2 = R^3*(x^2-1))
    (hn : x^8 ≤ k/8*(7*R*(x^2-1)+y)) : False := by
  obtain ⟨hk, _, _, hk1, hk2, _⟩ := constants
  have hx0 : 0 < x := by linarith
  have hz : 0 ≤ x^2-1 := by nlinarith
  have h1 : k/8*(7*R*(x^2-1)) ≤ 5/3*x^5*(x^2-1) := by
    calc
      _ ≤ k/8*(7*(331/10*x^5)*(x^2-1)) := by gcongr
      _ = (k*7/8*(331/10))*x^5*(x^2-1) := by ring
      _ ≤ _ := by gcongr
  have h2 : (k/8*y)^2 ≤ 9/100*x^15*(x^2-1) := by
    calc
      _ = (k/8)^2/21*(R^3*(x^2-1)) := by rw [← hy]; ring
      _ ≤ (k/8)^2/21*((331/10*x^5)^3*(x^2-1)) := by gcongr
      _ = (k/8)^2/21*(331/10)^3*x^15*(x^2-1) := by ring
      _ ≤ _ := by gcongr
  have ha : 0 ≤ x^3-5/3*(x^2-1) := by
    linarith only [mul_nonneg (sq_nonneg (x-1)) hx0.le, sq_nonneg (x-3/2)]
  have ha' : x^5*(x^3-5/3*(x^2-1)) ≤ k/8*y := by linarith only [h1,hn]
  have hp : (x^5*(x^3-5/3*(x^2-1)))^2 ≤ (k/8*y)^2 := by gcongr
  linarith only [mul_lt_mul_of_pos_left (positive_poly hx hu) (show 0 < x^10 by positivity),hp,h2]

def Budget (N R : ℝ) : Prop := ∀ h : ℝ, 0 < h → h ≤ 2/7 →
  ∃ y : ℝ, 6*y^2 = h*R^3*(N-1) ∧ 8*h*N^4 ≤ k*(2*R*(N-1)+h*y)

/-- Windows for each chosen weight. The PDE-to-window construction is external. -/
def WallData (N R : ℝ) : Prop := ∀ h : ℝ, 0 < h → h ≤ 2/7 →
  ∃ S y : ℝ, 6*y^2 = h*R^3*(N-1) ∧ 8*h*S = 2*R*(N-1)+h*y ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → Nonempty (Windows N S δ)

theorem budget_of_windows {N R : ℝ} (hn : 9/5 ≤ N) (hw : WallData N R) :
    Budget N R := by
  intro h hh hc
  obtain ⟨S,y,hy,hs,hw'⟩ := hw h hh hc
  refine ⟨y,hy,?_⟩
  rw [← hs]
  linarith only [mul_le_mul_of_nonneg_left (fourth_power hn hw') hh.le]

theorem optimal {N R h : ℝ} (hn : 9/5 ≤ N) (hr : 0 < R) (hb : Budget N R)
    (hh : 0 < h) (hc : h ≤ 2/7) (he : h^3*R = 96*(N-1)) :
    N^12 ≤ C10*R^4*(N-1)^2 := by
  obtain ⟨y,hy,hineq⟩ := hb h hh hc
  have hk := constants.1
  have hn1 : 0 < N-1 := by linarith
  have hn0 : 0 < N := by linarith
  have hh1 : h*y ≤ 4*R*(N-1) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    linarith only [congrArg (fun t : ℝ => t*h^2) hy,
      congrArg (fun t : ℝ => t*R^2*(N-1)) he]
  have hh2 : 8*h*N^4 ≤ 6*k*R*(N-1) := by
    linarith only [hineq, mul_le_mul_of_nonneg_left hh1 hk.le]
  apply le_of_mul_le_mul_left _ (show 0 < 512*96*(N-1) by positivity)
  calc
    _ = (8*h*N^4)^3*R := by
      linarith only [congrArg (fun t : ℝ => t*N^12) he]
    _ ≤ (6*k*R*(N-1))^3*R := by gcongr
    _ = _ := by unfold C10; ring

theorem capped {N R : ℝ} (hn : 9/5 ≤ N) (hr : 0 < R) (hb : Budget N R)
    (hc : R ≤ 4116*(N-1)) : N^10 ≤ C10*R^4 := by
  obtain ⟨hk, hC, hC1, _, _, hk3, _⟩ := constants
  obtain ⟨y,hy,hineq⟩ := hb (2/7) (by norm_num) le_rfl
  have hn0 : 0 < N := by linarith
  have hn1 : 0 < N-1 := by linarith
  have h1 : 21*y^2 = R^3*(N-1) := by linarith only [hy]
  have h2 : N^4 ≤ k/8*(7*R*(N-1)+y) := by linarith only [hineq]
  have h3 : y ≤ 14*R*(N-1) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    linarith only [h1,mul_le_mul_of_nonneg_left hc (show 0 ≤ R^2*(N-1) by positivity)]
  have h4 : N^4 ≤ 625*N^2 := by
    calc
      N^4 ≤ 21*k/8*R*(N-1) := by linarith only [h2,mul_le_mul_of_nonneg_left h3 hk.le]
      _ ≤ 21*k/8*(4116*(N-1))*(N-1) := by gcongr
      _ = (21*k/8*4116)*(N-1)^2 := by ring
      _ ≤ 625*N^2 := by gcongr; linarith
  have h5 : N ≤ 25 := by
    have h6 : N^2 ≤ 625 := by
      apply le_of_mul_le_mul_right _ (show 0 < N^2 by positivity)
      linarith only [h4]
    nlinarith
  by_contra! hbad
  let x := Real.sqrt N
  have hx : x^2 = N := Real.sq_sqrt hn0.le
  have hx0 : 0 ≤ x := Real.sqrt_nonneg N
  have hx1 : 1 ≤ x := by nlinarith
  have hu : x ≤ 5 := by nlinarith
  have hb' : R ≤ 331/10*x^5 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    apply le_of_mul_le_mul_left _ hC
    calc
      _ ≤ N^10 := hbad.le
      _ ≤ (C10*(331/10)^4)*N^10 := le_mul_of_one_le_left (by positivity) hC1.le
      _ = _ := by rw [← hx]; ring
  apply cap_contradiction (y := y) hx1 hu hr.le hb'
  · rw [hx]; exact h1
  · rw [show x^8 = N^4 by rw [← hx]; ring, hx]
    exact h2

theorem both_regimes {N R : ℝ} (hn : 9/5 ≤ N) (hr : 0 < R) (hb : Budget N R) :
    N^10 ≤ C10*R^4 := by
  rcases le_total R (4116*(N-1)) with hc|hc
  · exact capped hn hr hb hc
  have hf : Continuous (fun h : ℝ => h^3*R) := (continuous_id.pow 3).mul continuous_const
  have hi : 96*(N-1) ∈ Icc ((0:ℝ)^3*R) ((2/7)^3*R) := by
    constructor <;> linarith
  obtain ⟨h,hm,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2/7) hf.continuousOn hi
  change h^3*R = 96*(N-1) at he
  have hh : 0 < h := by
    refine lt_of_le_of_ne hm.1 ?_
    intro hz
    rw [← hz] at he
    linarith
  have h12 := optimal hn hr hb hh hm.2 he
  have hC := constants.2.1
  have hn0 : 0 < N := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < N^2 by positivity)
  calc
    N^10*N^2 = N^12 := by ring
    _ ≤ C10*R^4*(N-1)^2 := h12
    _ ≤ C10*R^4*N^2 := by gcongr <;> linarith

/-- The low-N premise follows on paper from energy and vertical Poincare.
The two-window premise follows on paper from the paired-kernel calculation. -/
theorem finite_bound {N R : ℝ} (hr : 0 < R) (hlo : 1 < N → 150 ≤ R)
    (hw : 9/5 ≤ N → WallData N R) : N ≤ 1 ∨ N^10 ≤ C10*R^4 := by
  rcases le_or_gt N 1 with h|h
  · exact Or.inl h
  right
  rcases le_total (9/5) N with hn|hn
  · exact both_regimes hn hr (budget_of_windows hn (hw hn))
  obtain ⟨_,hC,_,_,_,_,hc,_⟩ := constants
  have hr' := hlo h
  calc
    N^10 ≤ (9/5:ℝ)^10 := by gcongr
    _ ≤ C10*150^4 := hc
    _ ≤ C10*R^4 := by gcongr

#print axioms inner_pair
#print axioms middle_pair
#print axioms outer_pair
#print axioms band_mass
#print axioms positive_poly
#print axioms constants
#print axioms optimal
#print axioms capped
#print axioms finite_bound
end Paired
