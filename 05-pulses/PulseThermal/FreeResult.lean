import PulseThermal.FreeRoot

/-! The unconstrained two-time problem at half duty has an infimum but
no optimizing pair. The result includes times later than one period. -/

noncomputable section
open Set
namespace PulseThermal.Free

def freeRadius := sInf (allBounds (1/2))

theorem free_optimum :
    ∃ A B C p E l t r s : ℝ, Ripple A B C p E l t r s ∧
    A ∈ Icc (1.00118947168689219652123051:ℝ) 1.00118947168689219652123052 ∧
    B ∈ Icc (0.49999795070677813332295558:ℝ) 0.49999795070677813332295559 ∧
    C ∈ Icc (0.17106372178084456282360362:ℝ) 0.17106372178084456282360363 ∧
    p ∈ Icc (0.57060730709726513851019597:ℝ) 0.57060730709726513851019598 ∧
    E ∈ Icc (0.00119152098011406319827492:ℝ) 0.00119152098011406319827493 ∧
    freeRadius = E ∧ IsGLB (allBounds (1/2)) E ∧ E ∉ allBounds (1/2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ h ∈ Ioo 0 (1-p), achievable (1/2) p (p+h) (E+ε)) := by
  obtain ⟨x,hx,hs⟩ := Chart.exists_ripple
  unfold Root.solved at hs
  have upper := (Chart.loc3 x hx).2
  have hu : Root.runAll Chart.chart x 3 < 1 := upper.trans_lt (by norm_num)
  obtain ⟨hglb,hn⟩ := hs.infimum hu
  have hnemp : (allBounds (1/2)).Nonempty := by
    obtain ⟨w,hw,h⟩ := hs.approach hu zero_lt_one
    exact ⟨_,_,_,hs.hp,lt_add_of_pos_right _ hw.1,h⟩
  exact ⟨_,_,_,_,_,_,_,_,_,hs,Chart.loc0 x hx,Chart.loc1 x hx,Chart.loc2 x hx,Chart.loc3 x hx,
    Chart.loc4 x hx,hglb.csInf_eq hnemp,hglb,hn,fun _ he => hs.approach hu he⟩

theorem free_error :
    freeRadius ∈ Icc (0.00119152098011406319827492:ℝ) 0.00119152098011406319827493 :=
  by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,rfl',_⟩ := free_optimum
    rwa [rfl']

theorem no_pair (u v : ℝ) (hu : 0 < u) (huv : u < v) (f : ℝ → ℝ → ℝ) :
    ∃ μ : Law, μ.Physical ∧ freeRadius < |μ.peak (1/2)-f (μ.moment u) (μ.moment v)| := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,he,_,hn,_⟩ := free_optimum
  by_contra! h
  apply hn
  rw [← he]
  exact ⟨u,v,hu,huv,f,h⟩

/-- Restricting both distinct samples to the off-time fraction of the
clock still gives the same infimum. The input for these samples is a step. -/
theorem after_on_time (ε : ℝ) (hε : 0 < ε) :
    ∃ u v : ℝ, 1/2 < u ∧ u < v ∧ v < 1 ∧ achievable (1/2) u v (freeRadius+ε) := by
  obtain ⟨_,_,_,p,_,_,_,_,_,_,_,_,_,hp,_,he,_,_,ha⟩ := free_optimum
  obtain ⟨w,hw,h⟩ := ha ε hε
  rw [he]
  exact ⟨p,p+w,lt_of_lt_of_le (by norm_num) hp.1,lt_add_of_pos_right _ hw.1,
    by linarith only [hw.2],h⟩

end PulseThermal.Free
