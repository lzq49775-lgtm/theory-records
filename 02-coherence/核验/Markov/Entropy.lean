import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! All sums run over ordered pairs. Thus a pair of opposite positive
fluxes contributes twice the single terms defined here to either rate. -/
noncomputable section
namespace Five.Bridge
open Real Set Finset
set_option maxHeartbeats 800000

def eps (a b : ℝ) := (a-b)^2/(a+b)
def ent (a b : ℝ) := (a-b)*Real.log (a/b)/2

private def gap (x : ℝ) := Real.log x - 2*(x-1)/(x+1)

private theorem strict_log {x : ℝ} (hx : 1 < x) :
    2*(x-1)/(x+1) < Real.log x := by
  have hd (u : ℝ) (hu : 1 ≤ u) :
      HasDerivAt gap ((u-1)^2/(u*(u+1)^2)) u := by
    have hp : 0 < u := by linarith
    have hq : 0 < u+1 := by linarith
    unfold gap
    convert (Real.hasDerivAt_log hp.ne').sub
      ((((hasDerivAt_id' u).sub_const 1).const_mul 2).div
        ((hasDerivAt_id' u).add_const 1) hq.ne') using 1
    field_simp
    ring
  have hm : StrictMonoOn gap (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (1 : ℝ))
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    intro u hu
    rw [interior_Ici,Set.mem_Ioi] at hu
    rw [(hd u hu.le).deriv]
    have hp : 0 < u := by linarith
    have hq : 0 < u-1 := by linarith
    positivity
  have h := hm (show 1 ∈ Ici (1 : ℝ) from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp [gap] at h
  linarith

private theorem eps_lt_ent_of_gt {a b : ℝ} (hb : 0 < b) (h : b < a) :
    eps a b < ent a b := by
  have hs := strict_log ((one_lt_div hb).mpr h)
  have ha : 0 < a := hb.trans h
  have hp : 0 < a+b := by positivity
  have he : 2*(a/b-1)/(a/b+1) = 2*(a-b)/(a+b) := by
    field_simp
  rw [he] at hs
  unfold eps ent
  have hk := mul_lt_mul_of_pos_left hs (sub_pos.mpr h)
  linarith only [hk,show (a-b)*(2*(a-b)/(a+b)) = 2*((a-b)^2/(a+b)) by ring]

theorem eps_lt_ent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a ↔ 0 < b) (h : a ≠ b) : eps a b < ent a b := by
  rcases lt_or_gt_of_ne h with hab | hab
  · have hb' := ha.trans_lt hab
    have ha' := hs.mpr hb'
    have he := eps_lt_ent_of_gt ha' hab
    rw [show eps a b = eps b a by unfold eps; rw [add_comm a b]; ring,
        show ent a b = ent b a by
          unfold ent
          rw [Real.log_div ha'.ne' hb'.ne', Real.log_div hb'.ne' ha'.ne']
          ring]
    exact he
  · exact eps_lt_ent_of_gt (hs.mp (hb.trans_lt hab)) hab

variable {ι : Type*} [Fintype ι]
def sigmaPS (f : ι → ι → ℝ) := ∑ i, ∑ j, eps (f i j) (f j i)
def sigma (f : ι → ι → ℝ) := ∑ i, ∑ j, ent (f i j) (f j i)

/-- A zero pair contributes zero to both sums. One-sided positive pairs
are excluded for the logarithmic rate only. -/
theorem sigmaPS_lt {f : ι → ι → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (hs : ∀ i j, 0 < f i j ↔ 0 < f j i) (hj : ∃ i j, f i j ≠ f j i) :
    sigmaPS f < sigma f := by
  have hle (i j : ι) : eps (f i j) (f j i) ≤ ent (f i j) (f j i) := by
    by_cases h : f i j = f j i
    · simp [eps,ent,h]
    · exact (eps_lt_ent (hf i j) (hf j i) (hs i j) h).le
  obtain ⟨a,b,h⟩ := hj
  exact sum_lt_sum (fun i _ => sum_le_sum (fun j _ => hle i j))
    ⟨a,mem_univ _,sum_lt_sum (fun j _ => hle a j)
      ⟨b,mem_univ _,eps_lt_ent (hf a b) (hf b a) (hs a b) h⟩⟩
end Five.Bridge
