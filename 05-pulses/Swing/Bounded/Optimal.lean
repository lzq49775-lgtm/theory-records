import Swing.Bounded.Pair
import Swing.Bounded.Endpoints

/-! The compact two-coordinate problem gives the exact minimax value
against every estimator, including nonlinear or discontinuous ones. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Swing.Cycle.Bounded

variable {n : ℕ} {z : Point} {d M L j m s : ℝ} {E : Thermo.Est n}

theorem radius_eq (hn : 3 ≤ n) (he : j = objective n d M L z) :
    radius n z d M L = (j+2*d)/(L+j+2*d) := by
  have h := obj_eq hn z d M L
  rw [← he,cost] at h
  have h1 : L+margin n z d M = (j+2*d)*(height n z-1) := by
    unfold margin
    linarith only [h]
  have h2 : height n z*L+margin n z d M = (L+j+2*d)*(height n z-1) := by
    linarith only [h1]
  rw [radius,h1,h2,mul_div_mul_right _ _ (sub_pos.mpr (large hn z)).ne']

theorem test (hn : 3 ≤ n) (hc : Conditions n d M j z m) (hd : 0 ≤ d)
    (hL : 0 < L) (hj : 0 < j) (hs : safe n d M L s E)
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/2)) :
    2*j+4*d ≤ s*(2*max L (negative n z d j m h) + 2*j+4*d) := by
  obtain ⟨A,B,t,ha,hb,he,hm⟩ := experiments hn hc hd L hh
  have hl : L ≤ amplitude B := hm.symm ▸ le_max_left _ _
  have hu : L ≤ amplitude A := by linarith only [hl,he,hj,hd]
  have h1 := (abs_le.mp (hs A (hL.trans_le hu) hu t ha)).1
  have h2 := (abs_le.mp (hs B (hL.trans_le hl) hl t hb)).2
  have ht : amplitude A + amplitude B = 2*max L (negative n z d j m h) + 2*j+4*d := by
    linarith only [he,hm]
  rw [← ht]
  linarith only [h1,h2,he]

theorem lower (hn : 3 ≤ n) (ho : Odd n) (hc : Conditions n d M j z m)
    (hd : 0 ≤ d) (hL : 0 < L) (hj : 0 < j) (he : j = objective n d M L z)
    (hs : safe n d M L s E) : radius n z d M L ≤ s := by
  let f := fun h => s*(2*max L (negative n z d j m h)+2*j+4*d)
  have hf : ContinuousAt f 0 := by
    have h := continuous_negative n z d j m
    exact continuousAt_const.mul (((continuousAt_const.mul (continuousAt_const.max h)).add
      continuousAt_const).add continuousAt_const)
  have hevt : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (1/2:ℝ) :=
    Filter.Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds)
  have hv : ∀ᶠ h in 𝓝[>] (0:ℝ), 2*j+4*d ≤ f h :=
    hevt.mono (fun _ hh => test hn hc hd hL hj hs hh)
  have h := ge_of_tendsto (hf.continuousWithinAt (s:=Ioi (0:ℝ))) hv
  unfold f at h
  rw [negative_eq hn ho hc hj he,max_self] at h
  rw [radius_eq hn he,div_le_iff₀ (by positivity : 0 < L+j+2*d)]
  linarith only [h]

theorem certificate (hn : 3 ≤ n) (ho : Odd n) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hL : 0 < L) (he : j = objective n d M L z) (hc : Conditions n d M j z m) :
    solves n d M L (radius n z d M L) (rule n z d M L) := by
  have hj : 0 < j := he.symm ▸ obj_pos hn hd hM hL hc.reg.1
  exact ⟨upper hn ho hc.reg hd hM hL,fun _ _ => lower hn ho hc hd hL hj he⟩

theorem odd_optimal (hn : 3 ≤ n) (ho : Odd n) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hL : 0 < L) : (∃ z, optimal n d M L z) ∧
      ∀ z, optimal n d M L z → solves n d M L (radius n z d M L) (rule n z d M L) := by
  refine ⟨exists_optimal hn d M L,?_⟩
  intro z hz
  have hj := obj_pos hn hd hM hL hz.1
  obtain ⟨m,hc⟩ := conditions hn ho hz rfl hj hM
  exact certificate hn ho hd hM hL rfl hc

end PulseThermal.Swing.Cycle.Bounded
