import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# A two-wall estimate for stress-free convection

An independent one-dimensional flux lemma and its consequence for a family
of finite-time profiles. The PDE-to-profile reduction is external to this file.
The polynomials can be checked without numerical quadrature.
-/

noncomputable section
namespace ConvectionBound

open Set Filter Topology


open scoped InnerProductSpace

/-- A smooth wall profile with the horizontal mean removed. In the application
H is an L² space over both walls, the horizontal cell, and a time window.
The sign of the inward coordinate disappears in the derivative norm. -/
theorem wall_flux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {θ θ' w : ℝ → H} {g u V : ℝ → ℝ} {A δ J : ℝ}
    (hzero : θ 0 = 0) (hv0 : V 0 = 0)
    (hc : ContinuousOn θ (Icc 0 1)) (hvc : ContinuousOn V (Icc 0 1))
    (hd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt θ (θ' x) (Ici x) x)
    (hvd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt V (u x) (Ici x) x)
    (hgrad : ∀ x ∈ Ico (0 : ℝ) 1, ‖θ' x‖ ≤ δ*u x)
    (hw : ∀ x ∈ Ioo (0 : ℝ) 1, ‖w x‖ ≤ A*δ*x)
    (hj : ∀ x ∈ Ioo (0 : ℝ) 1, J ≤ g x + ⟪w x, θ x⟫_ℝ)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    J ≤ g x + (A*δ^2)*x*V x := by
  have hθ : ‖θ x‖ ≤ δ*V x := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (B := fun y => δ*V y) (B' := fun y => δ*u y) hc hd _
      (continuousOn_const.mul hvc) _ hgrad (Ioo_subset_Icc_self hx)
    · simp [hzero, hv0]
    · exact fun y hy => (hvd y hy).const_mul δ
  have hwx := hw x hx
  calc
    J ≤ g x + ⟪w x, θ x⟫_ℝ := hj x hx
    _ ≤ g x + ‖w x‖*‖θ x‖ := add_le_add le_rfl (real_inner_le_norm (w x) (θ x))
    _ ≤ g x + A*δ*x*(δ*V x) := by
      exact add_le_add le_rfl (mul_le_mul hwx hθ (norm_nonneg _) ((norm_nonneg _).trans hwx))
    _ = g x + (A*δ^2)*x*V x := by ring

def P (x : ℝ) := 1 - 7/3*x^2 + 4/3*x^3
def Q (x : ℝ) := 11/60 - x^2/2 + 7/12*x^4 - 4/15*x^5
def a (x : ℝ) := x - 49/45*x^5 + 28/27*x^6 - 16/63*x^7
def b (x : ℝ) := 121/3600*x - 11/180*x^3 + 167/1800*x^5 - 11/675*x^6
  - 1/12*x^7 + 1/30*x^8 + 49/1296*x^9 - 7/225*x^10 + 16/2475*x^11

theorem P_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ P x := by
  have h : 0 ≤ 1 + x - 4/3*x^2 := by nlinarith [hx.1, hx.2]
  rw [show P x = (1-x)*(1+x-4/3*x^2) by unfold P; ring]
  exact mul_nonneg (sub_nonneg.mpr hx.2) h

theorem Q_deriv (x : ℝ) : HasDerivAt Q (-x * P x) x := by
  have u := hasDerivAt_id' x
  have c := hasDerivAt_const x (11/60 : ℝ)
  apply (((c.sub ((u.pow 2).div_const 2)).add ((u.pow 4).const_mul (7/12))).sub
    ((u.pow 5).const_mul (4/15))).congr_deriv
  unfold P
  ring

theorem a_deriv (x : ℝ) : HasDerivAt a (2*P x - P x ^ 2) x := by
  have u := hasDerivAt_id' x
  apply (((u.sub ((u.pow 5).const_mul (49/45))).add ((u.pow 6).const_mul (28/27))).sub
    ((u.pow 7).const_mul (16/63))).congr_deriv
  unfold P
  ring

theorem b_deriv (x : ℝ) : HasDerivAt b (Q x ^ 2) x := by
  have u := hasDerivAt_id' x
  have h₁ := ((u.const_mul (121/3600)).sub ((u.pow 3).const_mul (11/180))).add
    ((u.pow 5).const_mul (167/1800))
  have h₂ := ((h₁.sub ((u.pow 6).const_mul (11/675))).sub
    ((u.pow 7).const_mul (1/12))).add ((u.pow 8).const_mul (1/30))
  apply (((h₂.add ((u.pow 9).const_mul (49/1296))).sub
    ((u.pow 10).const_mul (7/225))).add ((u.pow 11).const_mul (16/2475))).congr_deriv
  unfold Q
  ring

/-- The pointwise inequality follows by completing two squares. -/
theorem squares {x g u v J t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hj : 0 ≤ J)
    (hf : J ≤ g + t*x*v) :
    0 ≤ (g^2 + u^2) - (J^2 * ((2*P x - P x ^ 2) - t^2 * Q x ^ 2)
      + 2*t*J*((-x * P x)*v + Q x*u)) := by
  have hp := mul_nonneg (mul_nonneg hj (P_nonneg hx)) (sub_nonneg.mpr hf)
  linarith only [sq_nonneg (g-J*P x), sq_nonneg (u-t*J*Q x), hp]

/-- g is the mean conductive flux, u controls the temperature fluctuation,
V its accumulated bound, and E the accumulated vertical energy on [0,1]. -/
structure Profiles (J t : ℝ) where
  g : ℝ → ℝ
  u : ℝ → ℝ
  V : ℝ → ℝ
  E : ℝ → ℝ
  V0 : V 0 = 0
  E0 : E 0 = 0
  Vcts : ContinuousOn V (Icc 0 1)
  Ects : ContinuousOn E (Icc 0 1)
  Vder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt V (u x) x
  Eder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt E (g x ^ 2 + u x ^ 2) x
  flux : ∀ x ∈ Ioo (0 : ℝ) 1, J ≤ g x + t*x*V x

/-- No positivity, monotonicity, or profile shape is postulated for g or u. -/
theorem wall_energy {J t : ℝ} (p : Profiles J t) (hj : 0 ≤ J) :
    J^2 * (656/945 - t^2 * (541/44550)) ≤ p.E 1 := by
  let F := fun x => p.E x - (J^2 * (a x - t^2 * b x) + 2*t*J*(Q x*p.V x))
  let D := fun x => (p.g x ^ 2 + p.u x ^ 2) - (J^2 * ((2*P x - P x ^ 2) - t^2 * Q x ^ 2)
      + 2*t*J*((-x * P x)*p.V x + Q x*p.u x))
  have hder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (D x) x := by
    intro x hx
    exact (p.Eder x hx).sub ((((a_deriv x).sub ((b_deriv x).const_mul (t^2))).const_mul
      (J^2)).add (((Q_deriv x).mul (p.Vder x hx)).const_mul (2*t*J)))
  have hc : ContinuousOn F (Icc 0 1) := by
    have ha : Continuous a := continuous_iff_continuousAt.mpr fun x => (a_deriv x).continuousAt
    have hb : Continuous b := continuous_iff_continuousAt.mpr fun x => (b_deriv x).continuousAt
    have hq : Continuous Q := continuous_iff_continuousAt.mpr fun x => (Q_deriv x).continuousAt
    exact p.Ects.sub ((continuousOn_const.mul
      (ha.continuousOn.sub (continuousOn_const.mul hb.continuousOn))).add
      (continuousOn_const.mul (hq.continuousOn.mul p.Vcts)))
  have hm : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun x hx => (hder x hx).hasDerivWithinAt
    · rw [interior_Icc]
      exact fun x hx => squares (Ioo_subset_Icc_self hx) hj (p.flux x hx)
  have h := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have ha1 : a 1 = 656/945 := by norm_num [a]
  have hb1 : b 1 = 541/44550 := by norm_num [b]
  have hq1 : Q 1 = 0 := by norm_num [Q]
  simp only [F, p.V0, p.E0, ha1, hb1, hq1, show a 0 = 0 by norm_num [a],
    show b 0 = 0 by norm_num [b], mul_zero, zero_mul, add_zero, sub_zero] at h
  exact sub_nonneg.mp h

/-- Hypotheses on the finite time windows at wall thickness δ.
S bounds the squared vertical-velocity slope in the mean-square estimate.
The energy budget charges *both* boundary layers to the same total D. -/
structure Windows (N S δ : ℝ) where
  J : ℕ → ℝ
  t : ℕ → ℝ
  D : ℕ → ℝ
  Jlim : Tendsto J atTop (𝓝 N)
  tlim : Tendsto (fun i => t i ^ 2) atTop (𝓝 (S*δ^4))
  Dlim : Tendsto D atTop (𝓝 N)
  data : ∀ᶠ i in atTop, 0 ≤ J i ∧ ∃ p : Profiles (J i) (t i), 2*δ*p.E 1 ≤ D i

theorem layer_limit {N S δ : ℝ} (w : Windows N S δ) (hd : 0 < δ) :
    2*δ*(N^2 * (656/945 - S*δ^4*(541/44550))) ≤ N := by
  have h : Tendsto (fun i => 2*δ*(w.J i ^ 2 * (656/945 - w.t i ^ 2*(541/44550))))
      atTop (𝓝 (2*δ*(N^2 * (656/945 - S*δ^4*(541/44550))))) :=
    tendsto_const_nhds.mul ((w.Jlim.pow 2).mul
      (tendsto_const_nhds.sub (w.tlim.mul tendsto_const_nhds)))
  apply le_of_tendsto_of_tendsto h w.Dlim
  filter_upwards [w.data] with i hi
  obtain ⟨hj, p, hp⟩ := hi
  exact le_trans (mul_le_mul_of_nonneg_left (wall_energy p hj) (by positivity)) hp

/-- Exact rational multiplier at the fourth-power level. -/
def k : ℝ := 8282169/144100000

theorem fourth_power {N S : ℝ} (hn : 9/5 ≤ N)
    (hw : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → Nonempty (Windows N S δ)) :
    N^4 ≤ k*S := by
  have hn0 : 0 < N := by linarith
  have hδ : 0 < 9/(10*N) := by positivity
  have hhalf : 9/(10*N) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 10*N)]
    linarith
  obtain ⟨w⟩ := hw _ hδ hhalf
  have hh := layer_limit w hδ
  have hid : (2*(9/(10*N))*(N^2 * (656/945 - S*(9/(10*N))^4*(541/44550))) - N)*N^3 =
      131/525 * (N^4 - k*S) := by
    unfold k
    field_simp
    ring
  have hz := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by positivity : 0 ≤ N^3)
  rw [hid] at hz
  linarith only [hz]

/-- The conditional heat bound. C is the original prefactor to the tenth
power. In dimension n use C = 15*(n+1)/2048 and R = Ra. -/
theorem heat_bound {N S C R : ℝ} (hn : 9/5 ≤ N) (hc : 0 ≤ C)
    (hv : S^3 ≤ C * R^4 * (N-1)^2)
    (hw : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → Nonempty (Windows N S δ)) :
    N^10 ≤ k^3 * C * R^4 := by
  have hn0 : 0 < N := by linarith
  have hk : 0 ≤ k := by unfold k; norm_num
  have h4 := fourth_power hn hw
  have h2 : (N-1)^2 ≤ N^2 := by nlinarith
  have ht : S^3 ≤ C*R^4*N^2 :=
    le_trans hv (mul_le_mul_of_nonneg_left h2 (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < N^2)
  calc
    N^10 * N^2 = (N^4)^3 := by ring
    _ ≤ (k*S)^3 := by gcongr
    _ = k^3*S^3 := by ring
    _ ≤ k^3*(C*R^4*N^2) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = k^3*C*R^4*N^2 := by ring

/-- The constants in the two vorticity estimates are tracked separately.
Here S is an upper slope bound squared, e is the mean enstrophy,
and F controls the averaged vertical quartic dissipation. -/
theorem from_moments {N S e F n R : ℝ}
    (hn : 9/5 ≤ N) (hdim : 0 ≤ n) (he : 0 ≤ e) (heq : e = R*(N-1))
    (hf : F ≤ (n+1)/48 * R^2 * e)
    (hs : S^3 ≤ (45/128)*e*F)
    (hw : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → Nonempty (Windows N S δ)) :
    N^10 ≤ k^3 * (15*(n+1)/2048) * R^4 := by
  apply heat_bound hn (by positivity) _ hw
  calc
    S^3 ≤ (45/128)*e*F := hs
    _ ≤ (45/128)*e*((n+1)/48*R^2*e) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (15*(n+1)/2048) * R^4 * (N-1)^2 := by rw [heq]; ring

/-- Strict decimal upper bounds using only comparisons of rational numbers. -/
theorem numerical_checks :
    k^3 * (45/2048) < (289756/1000000 : ℝ)^10 ∧
    k^3 * (60/2048) < (298213/1000000 : ℝ)^10 ∧
    k^3 < (425/1000 : ℝ)^10 := by
  norm_num [k]

#print axioms wall_flux
#print axioms wall_energy
#print axioms heat_bound
#print axioms from_moments
#print axioms numerical_checks
end ConvectionBound
