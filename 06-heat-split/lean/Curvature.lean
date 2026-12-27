import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Local propagation of negative duty curvature through a heating stage.
The upstream shifted outlet t and the cold-side fraction r are functions
of the branch heat-capacity rate w. The hot inlet H is fixed.
-/

noncomputable section
open Filter
open scoped Topology
namespace Curvature

/-- Differentiable nearby, with derivative differentiable at w. -/
def Regular (f : ℝ → ℝ) (w : ℝ) : Prop :=
  (∀ᶠ x in 𝓝 w, DifferentiableAt ℝ f x) ∧ DifferentiableAt ℝ (deriv f) w

def weighted (f : ℝ → ℝ) (x : ℝ) := x * f x
def curvature (f : ℝ → ℝ) (w : ℝ) := deriv (deriv (weighted f)) w
def outlet (H : ℝ) (t r : ℝ → ℝ) (x : ℝ) := t x + r x * (H - t x)

variable {w : ℝ} {t r : ℝ → ℝ}

/-- Product rule for the cumulative duty w f(w). -/
theorem product_rule (ht : Regular t w) :
    curvature t w = 2 * deriv t w + w * deriv (deriv t) w := by
  have hlocal : deriv (weighted t) =ᶠ[𝓝 w] fun x => t x + x * deriv t x := by
    filter_upwards [ht.1] with x hx
    simpa only [weighted, one_mul] using ((hasDerivAt_id' x).mul hx.hasDerivAt).deriv
  have h := ht.1.self_of_nhds.hasDerivAt.add ((hasDerivAt_id' w).mul ht.2.hasDerivAt)
  unfold curvature
  rw [hlocal.deriv_eq, h.deriv]
  ring

private theorem outlet_first (H : ℝ)
    (ht : DifferentiableAt ℝ t w) (hr : DifferentiableAt ℝ r w) :
    HasDerivAt (outlet H t r)
      ((1 - r w) * deriv t w + deriv r w * (H - t w)) w := by
  convert ht.hasDerivAt.add
    (hr.hasDerivAt.mul (HasDerivAt.const_sub H ht.hasDerivAt)) using 1
  ring

/-- The outlet is regular and inherits a negative slope and negative
cumulative duty curvature. No assumption of constant effectiveness. -/
theorem stage (H : ℝ) (ht : Regular t w) (hr : Regular r w)
    (hw : 0 < w) (hH : t w < H) (hbound : r w < 1)
    (hA : deriv t w ≤ 0) (hB : curvature t w ≤ 0)
    (hr' : deriv r w < 0) (hF : curvature r w < 0) :
    Regular (outlet H t r) w ∧ deriv (outlet H t r) w < 0 ∧
    curvature (outlet H t r) w =
      (1 - r w) * curvature t w - 2 * w * deriv r w * deriv t w +
        curvature r w * (H - t w) ∧
    curvature (outlet H t r) w < 0 := by
  have tt := ht.1.self_of_nhds
  have rr := hr.1.self_of_nhds
  have hlocal : deriv (outlet H t r) =ᶠ[𝓝 w]
      fun x => (1 - r x) * deriv t x + deriv r x * (H - t x) := by
    filter_upwards [ht.1, hr.1] with x hx hy
    exact (outlet_first H hx hy).deriv
  have h2 := (((HasDerivAt.const_sub 1 rr.hasDerivAt).mul ht.2.hasDerivAt).add
    (hr.2.hasDerivAt.mul (HasDerivAt.const_sub H tt.hasDerivAt))).congr_of_eventuallyEq hlocal
  have hu : Regular (outlet H t r) w := by
    refine ⟨?_, h2.differentiableAt⟩
    filter_upwards [ht.1, hr.1] with x hx hy
    exact (outlet_first H hx hy).differentiableAt
  have he : curvature (outlet H t r) w =
      (1 - r w) * curvature t w - 2 * w * deriv r w * deriv t w +
        curvature r w * (H - t w) := by
    rw [product_rule hu, product_rule ht, product_rule hr, h2.deriv,
      (outlet_first H tt rr).deriv]
    ring
  refine ⟨hu, ?_, he, ?_⟩
  · rw [(outlet_first H tt rr).deriv]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
      (sub_pos.mpr hbound).le hA) (mul_neg_of_neg_of_pos hr' (sub_pos.mpr hH))
  · rw [he]
    have hmix : 0 ≤ 2 * w * deriv r w * deriv t w :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr'.le) hA
    exact add_neg_of_nonpos_of_neg
      (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hbound).le hB).trans hmix))
      (mul_neg_of_neg_of_pos hF (sub_pos.mpr hH))

/-- Arithmetic mean driving force, d = 2 / UA + 1 / v. -/
def amtd (d x : ℝ) := 2 / (1 + d * x)

private theorem amtd_first {d : ℝ} (hd : 0 < d) (hw : 0 < w) :
    HasDerivAt (amtd d) (-d * (amtd d w * amtd d w) / 2) w := by
  have hn : 0 < 1 + d * w := by positivity
  convert (hasDerivAt_const w (2 : ℝ)).div
    (((hasDerivAt_id' w).const_mul d).const_add 1) hn.ne' using 1
  dsimp [amtd]
  field_simp
  ring

/-- For the arithmetic mean law, F(w) = w r(w) has F' = r²/2
and F'' = r r'. This verifies both strict sign conditions on r. -/
theorem amtd_curvature {d : ℝ} (hd : 0 < d) (hw : 0 < w) :
    Regular (amtd d) w ∧ deriv (amtd d) w < 0 ∧
    curvature (amtd d) w = amtd d w * deriv (amtd d) w ∧
    curvature (amtd d) w < 0 := by
  have hr := amtd_first hd hw
  have hlocal : deriv (amtd d) =ᶠ[𝓝 w] fun x => -d * (amtd d x * amtd d x) / 2 := by
    filter_upwards [lt_mem_nhds hw] with x hx
    exact (amtd_first hd hx).deriv
  have hreg : Regular (amtd d) w := by
    have h2 := (((hr.mul hr).const_mul (-d)).div_const 2).congr_of_eventuallyEq hlocal
    refine ⟨?_, h2.differentiableAt⟩
    filter_upwards [lt_mem_nhds hw] with x hx
    exact (amtd_first hd hx).differentiableAt
  have hweighted : deriv (weighted (amtd d)) =ᶠ[𝓝 w]
      fun x => amtd d x * amtd d x / 2 := by
    filter_upwards [lt_mem_nhds hw] with x hx
    have hn : 0 < 1 + d * x := by positivity
    unfold weighted
    rw [((hasDerivAt_id' x).mul (amtd_first hd hx)).deriv]
    dsimp [amtd]
    field_simp
    ring
  have hcurv : curvature (amtd d) w = amtd d w * deriv (amtd d) w := by
    unfold curvature
    rw [hweighted.deriv_eq, ((hr.mul hr).div_const 2).deriv, hr.deriv]
    ring
  have hp : 0 < amtd d w := by unfold amtd; positivity
  have hneg : deriv (amtd d) w < 0 := by
    rw [hr.deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) (mul_pos hp hp)) (by positivity)
  refine ⟨hreg, hneg, hcurv, ?_⟩
  rw [hcurv]
  exact mul_neg_of_pos_of_neg hp hneg

/-- Stages (H,d) are listed in reverse flow order. The shifted feed is zero. -/
def chain : List (ℝ × ℝ) → ℝ → ℝ
  | [] => fun _ => 0
  | (H,d) :: l => outlet H (chain l) (amtd d)

/-- Every stage heats the cold stream and satisfies 0 < r < 1 at w. -/
def Heating (w : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | (H,d) :: l => Heating w l ∧ 0 < d ∧ chain l w < H ∧ amtd d w < 1

/-- At any admissible rate the temperature decreases and the total
unweighted duty has negative second derivative for a nonempty train. -/
theorem chain_curvature (l : List (ℝ × ℝ)) (hw : 0 < w) (hl : Heating w l) (hne : l ≠ []) :
    Regular (chain l) w ∧ deriv (chain l) w < 0 ∧ curvature (chain l) w < 0 := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons s l ih =>
    obtain ⟨H,d⟩ := s
    obtain ⟨hl', hd, hH, hb⟩ := hl
    have base : Regular (chain l) w ∧ deriv (chain l) w ≤ 0 ∧ curvature (chain l) w ≤ 0 := by
      by_cases he : l = []
      · subst l
        have hz : Regular (chain []) w := by
          simp [Regular, chain, differentiableAt_const]
        rw [product_rule hz]
        exact ⟨hz, by simp [chain], by simp [chain]⟩
      · obtain ⟨ht, ha, hc⟩ := ih hl' he
        exact ⟨ht, ha.le, hc.le⟩
    obtain ⟨hr, hr', _, hf⟩ := amtd_curvature hd hw
    obtain ⟨hu, hu', _, hq⟩ := stage H base.1 hr hw hH hb base.2.1 base.2.2 hr' hf
    exact ⟨hu,hu',hq⟩

open Set

/-- Positive capacity rate and admissible heat exchange at every stage. -/
def Feasible (l : List (ℝ × ℝ)) (x : ℝ) : Prop := 0 < x ∧ Heating x l

/-- A branch lies strictly below its tangent away from the contact point. -/
theorem strict_tangent (l : List (ℝ × ℝ)) (hne : l ≠ []) {a b x y : ℝ}
    (hf : ∀ z ∈ Icc a b, Feasible l z)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : y ≠ x) :
    weighted (chain l) y - weighted (chain l) x <
      deriv (weighted (chain l)) x * (y - x) := by
  let Q := weighted (chain l)
  have hd : DifferentiableOn ℝ Q (Icc a b) := by
    intro z hz
    have ht := (chain_curvature l (hf z hz).1 (hf z hz).2 hne).1.1.self_of_nhds
    exact ((hasDerivAt_id' z).mul ht.hasDerivAt).differentiableAt.differentiableWithinAt
  have hn : ∀ z ∈ Icc a b, deriv (deriv Q) z < 0 :=
    fun z hz => (chain_curvature l (hf z hz).1 (hf z hz).2 hne).2.2
  have ha : StrictAntiOn (deriv Q) (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    · intro z hz
      exact (differentiableAt_of_deriv_ne_zero (hn z hz).ne).continuousAt.continuousWithinAt
    · exact fun z hz => hn z (interior_subset hz)
  change Q y - Q x < deriv Q x * (y - x)
  rcases lt_or_gt_of_ne hxy with hyx | hxy'
  · have hsub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope Q hyx (hd.continuousOn.mono hsub)
      (hd.mono (Ioo_subset_Icc_self.trans hsub))
    have ht := ha (hsub (Ioo_subset_Icc_self hz)) hx hz.2
    rw [he] at ht
    linarith only [(lt_div_iff₀ (sub_pos.mpr hyx)).mp ht]
  · have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope Q hxy' (hd.continuousOn.mono hsub)
      (hd.mono (Ioo_subset_Icc_self.trans hsub))
    have ht := ha hx (hsub (Ioo_subset_Icc_self hz)) hz.1
    rw [he] at ht
    exact (div_lt_iff₀ (sub_pos.mpr hxy')).mp ht

/-- Two nonempty trains share W. On any closed interval of feasible
splits, equality of the true marginal duties suffices for a strict
global maximum of the total duty, including comparison to endpoints. -/
theorem unique_split (l r : List (ℝ × ℝ)) (hl : l ≠ []) (hr : r ≠ [])
    {a b W x : ℝ} (hf : ∀ z ∈ Icc a b, Feasible l z ∧ Feasible r (W-z))
    (hx : x ∈ Icc a b)
    (he : deriv (weighted (chain l)) x = deriv (weighted (chain r)) (W-x)) :
    ∀ y ∈ Icc a b, y ≠ x →
      weighted (chain l) y + weighted (chain r) (W-y) <
      weighted (chain l) x + weighted (chain r) (W-x) := by
  intro y hy hne
  have flip : ∀ z ∈ Icc a b, W-z ∈ Icc (W-b) (W-a) :=
    fun _ hz => ⟨sub_le_sub_left hz.2 W, sub_le_sub_left hz.1 W⟩
  have hright : ∀ z ∈ Icc (W-b) (W-a), Feasible r z := by
    intro z hz
    have hz' : W-z ∈ Icc a b := ⟨by linarith only [hz.2], by linarith only [hz.1]⟩
    simpa only [sub_sub_cancel] using (hf (W-z) hz').2
  have h1 := strict_tangent l hl (fun z hz => (hf z hz).1) hx hy hne
  have h2 := strict_tangent r hr hright (flip x hx) (flip y hy) (by
    intro h
    exact hne (by linarith only [h]))
  rw [he] at h1
  linarith only [h1,h2]

#print axioms product_rule
#print axioms stage
#print axioms amtd_curvature
#print axioms chain_curvature
#print axioms strict_tangent
#print axioms unique_split
end Curvature
