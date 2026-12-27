import PulseThermal.RateAffine
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation

/-! Compactifying the two time choices for positive noise. With x in
the physical interval and U=exp(-u), x^u=U^(-log x) is continuous in U
even at U=0. At the two endpoints a term is zero or constant. -/
noncomputable section
open Set
namespace PulseThermal.Free

def compactPlane (a b c U V x : ℝ) :=
  a + b*U^(-Real.log x) + c*V^(-Real.log x)

variable {x u v U V a b c d r e : ℝ}

theorem swap_power (hx : 0 < x) (u : ℝ) :
    (Real.exp (-u))^(-Real.log x) = x^u := by
  rw [← Real.exp_mul,Real.rpow_def_of_pos hx,neg_mul_neg,mul_comm]

theorem short_term (h : U ∈ UnitSeg) (b : ℝ) :
    ∃ a k u : ℝ, 0 < u ∧ |k| ≤ |b| ∧
      ∀ x ∈ OpenUnit, b*U^(-Real.log x) = a+k*x^u := by
  rcases h.1.eq_or_lt with hu|hu
  · subst U
    exact ⟨0,0,1,zero_lt_one,by simp,fun x hx => by
      simp [Real.zero_rpow (neg_pos.mpr (Real.log_neg hx.1 hx.2)).ne']⟩
  rcases h.2.eq_or_lt with hz|hz
  · subst U
    exact ⟨b,0,1,zero_lt_one,by simp,fun x _ => by simp⟩
  refine ⟨0,b,-Real.log U,neg_pos.mpr (Real.log_neg hu hz),le_rfl,?_⟩
  intro x hx
  simpa only [zero_add,neg_neg,Real.exp_log hu] using
    congrArg (fun y : ℝ => b*y) (swap_power hx.1 (-Real.log U))

theorem uncompact (hU : U ∈ UnitSeg) (hV : V ∈ UnitSeg) (a b c : ℝ) :
    ∃ u v A B C : ℝ, 0 < u ∧ u < v ∧ |B|+|C| ≤ |b|+|c| ∧
      ∀ x ∈ OpenUnit, compactPlane a b c U V x = plane u v A B C x := by
  obtain ⟨a1,b1,u,hu,hb,eb⟩ := short_term hU b
  obtain ⟨a2,c1,v,hv,hc,ec⟩ := short_term hV c
  rcases lt_trichotomy u v with hl|he|hr
  · refine ⟨u,v,a+a1+a2,b1,c1,hu,hl,add_le_add hb hc,?_⟩
    intro x hx
    rw [compactPlane,plane,eb x hx,ec x hx]
    ring
  · subst v
    refine ⟨u,u+1,a+a1+a2,b1+c1,0,hu,lt_add_one _,?_,?_⟩
    · rw [abs_zero,add_zero]
      exact (abs_add_le _ _).trans (add_le_add hb hc)
    intro x hx
    rw [compactPlane,plane,eb x hx,ec x hx]
    ring
  refine ⟨v,u,a+a1+a2,c1,b1,hv,hr,?_,?_⟩
  · rw [add_comm |c1|]
    exact add_le_add hb hc
  intro x hx
  rw [compactPlane,plane,eb x hx,ec x hx]
  ring

theorem restore (hd : d ∈ OpenUnit) (he : 0 ≤ e) (hU : U ∈ UnitSeg) (hV : V ∈ UnitSeg)
    (h : ∀ x ∈ OpenUnit, |kernel d x-compactPlane a b c U V x| ≤ r-cost b c e) :
    r ∈ noiseBounds d e := by
  obtain ⟨u,v,A,B,C,hu,hv,hc,hp⟩ := uncompact hU hV a b c
  refine ⟨u,v,hu,hv,(noisy_affine hd.1 hu (hu.trans hv) he).mpr ⟨A,B,C,?_⟩⟩
  have hcont : Continuous (fun x : ℝ => |kernel d x-plane u v A B C x|) :=
    ((continuous_kernel hd.1).sub ((continuous_const.add
      (continuous_const.mul (Real.continuous_rpow_const hu.le))).add
      (continuous_const.mul (Real.continuous_rpow_const (hu.trans hv).le)))).abs
  have sub : OpenUnit ⊆ {x : ℝ | |kernel d x-plane u v A B C x| ≤ r-cost B C e} := by
    intro x hx
    change |kernel d x-plane u v A B C x| ≤ r-cost B C e
    rw [← hp x hx]
    exact (h x hx).trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hc he) _)
  have hh := closure_minimal sub (isClosed_le hcont continuous_const)
  rw [show closure OpenUnit = UnitSeg from closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hh
  exact fun _ hx => hh hx

end PulseThermal.Free
