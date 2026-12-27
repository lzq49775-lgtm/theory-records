/-
Standalone proof for Lean and mathlib 4.19.0.
The opening two modules are from SantosWork.
BSD 3-Clause License

Copyright (c) 2026, lzq49775-lgtm
All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice,
   this list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its
   contributors may be used to endorse or promote products derived from
   this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/- Rearrangement.lean -/
section
open MeasureTheory Set

namespace Santos

/-- The signed input from the two bath histories, convolved against an age kernel. -/
noncomputable def response (k h : ℝ → ℝ) : ℝ :=
  ∫ s in Ici (0 : ℝ), h s * k s

/-- Recent bath differences are -1 and older differences are +1. -/
noncomputable def synchronous (a s : ℝ) : ℝ := if s ≤ a then -1 else 1

private theorem synchronous_measurable (a : ℝ) : Measurable (synchronous a) := by
  exact Measurable.piecewise measurableSet_Iic measurable_const measurable_const

private theorem synchronous_bound (a s : ℝ) : ‖synchronous a s‖ ≤ 1 := by
  unfold synchronous
  split <;> simp

/-- Among signed histories bounded by one with a fixed initial weighted mass,
the matched synchronous history minimizes every future response whose kernel
ratio to the initial kernel is nonincreasing in the age. -/
theorem threshold_minimizes_response {g k h : ℝ → ℝ} {a : ℝ}
    (ha : 0 ≤ a)
    (hg : IntegrableOn g (Ici 0)) (hk : IntegrableOn k (Ici 0))
    (hpos : ∀ s ∈ Ici (0 : ℝ), 0 < g s)
    (hratio : AntitoneOn (fun s => k s / g s) (Ici 0))
    (hh : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hb : ∀ s ∈ Ici (0 : ℝ), |h s| ≤ 1)
    (hmass : response g h = response g (synchronous a)) :
    response k (synchronous a) ≤ response k h := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let c := k a / g a
  have hsμ : ∀ᵐ s ∂μ, s ∈ Ici (0 : ℝ) := ae_restrict_mem measurableSet_Ici
  have bh : ∀ᵐ s ∂μ, ‖h s‖ ≤ 1 :=
    hsμ.mono fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs
  have bs : ∀ᵐ s ∂μ, ‖synchronous a s‖ ≤ 1 :=
    ae_of_all _ (synchronous_bound a)
  have ms : AEStronglyMeasurable (synchronous a) μ :=
    (synchronous_measurable a).aestronglyMeasurable
  have ig : Integrable g μ := hg
  have ik : Integrable k μ := hk
  have isg := ig.bdd_mul' ms bs
  have isk := ik.bdd_mul' ms bs
  have ihg := ig.bdd_mul' hh bh
  have ihk := ik.bdd_mul' hh bh
  have hp : ∀ᵐ s ∂μ, synchronous a s * k s - c * (synchronous a s * g s) ≤
      h s * k s - c * (h s * g s) := by
    filter_upwards [hsμ] with s hs
    have bounds := abs_le.mp (hb s hs)
    have cp := hpos s hs
    by_cases hsa : s ≤ a
    · have hr : c * g s ≤ k s := (le_div_iff₀ cp).mp (hratio hs ha hsa)
      have prod := mul_nonneg (sub_nonneg.mpr bounds.1) (sub_nonneg.mpr hr)
      simp only [synchronous, if_pos hsa]
      nlinarith only [prod]
    · have hr : k s ≤ c * g s := (div_le_iff₀ cp).mp (hratio ha hs (le_of_not_ge hsa))
      have prod := mul_nonneg (sub_nonneg.mpr bounds.2) (sub_nonneg.mpr hr)
      simp only [synchronous, if_neg hsa]
      nlinarith only [prod]
  have comp := integral_mono_ae (isk.sub (isg.const_mul c)) (ihk.sub (ihg.const_mul c)) hp
  change (∫ s, synchronous a s * k s - c * (synchronous a s * g s) ∂μ) ≤
    ∫ s, h s * k s - c * (h s * g s) ∂μ at comp
  rw [integral_sub isk (isg.const_mul c), integral_sub ihk (ihg.const_mul c),
    integral_const_mul, integral_const_mul] at comp
  change (∫ s, h s * g s ∂μ) = ∫ s, synchronous a s * g s ∂μ at hmass
  rw [hmass] at comp
  exact (sub_le_sub_iff_right _).mp comp

/-- The maximum balanced crossover uses the infimum over all future times. -/
noncomputable def crossoverMagnitude (initial : ℝ) (future : ℝ → ℝ) : ℝ :=
  min initial (-sInf (future '' Ici 0))

/-- A pointwise smaller future response and identical initial separation cannot
reduce the crossover magnitude. The lower-bound hypothesis makes the infimum
meaningful even when the extremum is not attained. -/
theorem crossoverMagnitude_mono {initial : ℝ} {u v : ℝ → ℝ}
    (hu : BddBelow (u '' Ici 0)) (h : ∀ t ∈ Ici (0 : ℝ), u t ≤ v t) :
    crossoverMagnitude initial v ≤ crossoverMagnitude initial u := by
  apply min_le_min_left
  apply neg_le_neg
  apply le_csInf
  · exact ⟨v 0, 0, (show (0 : ℝ) ≤ 0 from le_rfl), rfl⟩
  · rintro y ⟨t, ht, rfl⟩
    exact (csInf_le hu ⟨t,ht,rfl⟩).trans (h t ht)

end Santos
end

/- Response.lean -/
section
open MeasureTheory Set

namespace Santos

/-- The temperature response of unit-amplitude baths is bounded by the
remaining mass of a nonnegative response kernel. -/
theorem abs_response_le {k h : ℝ → ℝ}
    (hk : IntegrableOn k (Ici 0)) (hk0 : ∀ s ∈ Ici (0 : ℝ), 0 ≤ k s)
    (hh : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hb : ∀ s ∈ Ici (0 : ℝ), |h s| ≤ 1) :
    |response k h| ≤ ∫ s in Ici (0 : ℝ), k s := by
  have hsμ : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), s ∈ Ici (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ici
  have bh : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), ‖h s‖ ≤ 1 :=
    hsμ.mono fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs
  have ihk := hk.bdd_mul' hh bh
  apply abs_integral_le_integral_abs.trans (integral_mono_ae ihk.abs hk ?_)
  filter_upwards [hsμ] with s hs
  have hk' := hk0 s hs
  rw [abs_mul, abs_of_nonneg hk']
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb s hs) hk'

/-- A synchronous swap has twice the kernel mass at ages greater than the
waiting time, less the total kernel mass. -/
theorem synchronous_response_eq_tail {k : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hk : IntegrableOn k (Ici 0)) :
    response k (synchronous a) =
      2 * (∫ s in Ioi a, k s) - ∫ s in Ici (0 : ℝ), k s := by
  have hfun : (fun s => synchronous a s * k s) =
      (fun s => 2 * (Ioi a).indicator k s - k s) := by
    funext s
    by_cases hs : s ≤ a
    · have hout : s ∉ Ioi a := not_lt.mpr hs
      simp [synchronous, hs, hout]
    · have hin : s ∈ Ioi a := lt_of_not_ge hs
      simp [synchronous, hs, hin, two_mul]
  have inter : Ici (0 : ℝ) ∩ Ioi a = Ioi a :=
    inter_eq_right.mpr (fun _ hs => ha.trans (le_of_lt hs))
  unfold response
  rw [hfun, integral_sub ((hk.indicator measurableSet_Ioi).const_mul (2 : ℝ)) hk,
    integral_const_mul, setIntegral_indicator measurableSet_Ioi, inter]

/-- The synchronous convolution is the relaxation-function formula for the
signed sample-temperature difference used in the delayed-cooling model. -/
theorem synchronous_response_eq {g E : ℝ → ℝ}
    (hint : ∀ t ≥ 0, IntegrableOn (fun s => g (t + s)) (Ici 0))
    (htail : ∀ t ≥ 0, ∀ a ≥ 0, (∫ s in Ioi a, g (t+s)) = E (t+a))
    {t w : ℝ} (ht : 0 ≤ t) (hw : 0 ≤ w) :
    response (fun s => g (t+s)) (synchronous w) = 2 * E (t+w) - E t := by
  rw [synchronous_response_eq_tail hw (hint t ht), htail t ht w hw,
    integral_Ici_eq_integral_Ioi, htail t ht 0 le_rfl, add_zero]

end Santos
end

/- Kernel.lean -/
section
/-! Positivity and the kernel-ratio order for a finite nonnegative
mixture of exponential relaxation modes. No ordering of the modes is needed. -/

namespace SpectralMemory

variable {ι : Type*} [Fintype ι]

/-- The memory kernel of the finite mixture. -/
noncomputable def kernel (p rate : ι → ℝ) (s : ℝ) : ℝ :=
  ∑ i, p i * rate i * Real.exp (-rate i * s)

theorem kernel_pos {p rate : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 < rate i) (hsum : ∑ i, p i = 1) (s : ℝ) :
    0 < kernel p rate s := by
  obtain ⟨i, hi, hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, p i ≠ 0 by rw [hsum]; exact one_ne_zero)
  apply Finset.sum_pos'
  · exact fun j _ => mul_nonneg (mul_nonneg (hp j) (hr j).le) (Real.exp_pos _).le
  · exact ⟨i, hi, mul_pos (mul_pos (lt_of_le_of_ne (hp i) (Ne.symm hpi)) (hr i))
      (Real.exp_pos _)⟩

private theorem covariance_nonneg (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hfg : ∀ i j, 0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i, w i * f i) * (∑ i, w i * g i) ≤
      (∑ i, w i * f i * g i) * (∑ i, w i) := by
  have h : 0 ≤ ∑ i, ∑ j, (w i * f i * g i * w j - w i * f i * (w j * g j)
      - w i * g i * (w j * f j) + w i * (w j * f j * g j)) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact (mul_nonneg (mul_nonneg (hw i) (hw j)) (hfg i j)).trans_eq (by ring)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith

/-- The ratio g(s+t)/g(s) is nondecreasing in the age s, in cross-multiplied form. -/
theorem kernel_cross {p rate : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 ≤ rate i) {s u t : ℝ} (hsu : s ≤ u) (ht : 0 ≤ t) :
    kernel p rate (s+t) * kernel p rate u ≤
      kernel p rate (u+t) * kernel p rate s := by
  let w := fun i => p i * rate i * Real.exp (-rate i * s)
  let f := fun i => Real.exp (-rate i * t)
  let g := fun i => Real.exp (-rate i * (u-s))
  have hw (i) : 0 ≤ w i := mul_nonneg (mul_nonneg (hp i) (hr i)) (Real.exp_pos _).le
  have hord {i j} (hij : rate i ≤ rate j) : f j ≤ f i ∧ g j ≤ g i :=
    ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hij) ht),
     Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hij) (sub_nonneg.mpr hsu))⟩
  have hfg (i j) : 0 ≤ (f i - f j) * (g i - g j) := by
    rcases le_total (rate i) (rate j) with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hord hij).1) (sub_nonneg.mpr (hord hij).2)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hord hji).1)
        (sub_nonpos.mpr (hord hji).2)
  have hf : kernel p rate (s+t) = ∑ i, w i * f i := by
    unfold kernel w f
    simp only [mul_add, Real.exp_add, mul_assoc]
  have hg : kernel p rate u = ∑ i, w i * g i := by
    unfold kernel w g
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc (p i * rate i), ← Real.exp_add,
      show -rate i * s + -rate i * (u-s) = -rate i * u by ring]
  have hfg' : kernel p rate (u+t) = ∑ i, w i * f i * g i := by
    unfold kernel w f g
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc (p i * rate i), ← Real.exp_add, mul_assoc (p i * rate i),
      ← Real.exp_add, show -rate i * s + -rate i * t + -rate i * (u-s) =
        -rate i * (u+t) by ring]
  rw [hf, hg, hfg']
  exact covariance_nonneg w f g hw hfg

theorem kernel_ratio_monotone {p rate : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hr : ∀ i, 0 < rate i) (hsum : ∑ i, p i = 1) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (fun s => kernel p rate (s+t) / kernel p rate s) := by
  intro s u hsu
  exact (div_le_div_iff₀ (kernel_pos hp hr hsum s) (kernel_pos hp hr hsum u)).mpr
    (kernel_cross hp (fun i => (hr i).le) hsu ht)

#print axioms kernel_ratio_monotone

end SpectralMemory
end

/- Tail.lean -/
section
/-! Tail integrals for finite exponential mixtures with positive rates.
The weights may be signed and the shifts need not be nonnegative. -/

open Filter MeasureTheory Set
open scoped Topology

namespace SpectralMemory

variable {ι : Type*} [Fintype ι]

private theorem mode_integrable {r : ℝ} (hr : 0 < r) (p t w : ℝ) :
    IntegrableOn (fun s => p * r * Real.exp (-r * (t+s))) (Ioi w) := by
  simp only [mul_add, Real.exp_add, ← mul_assoc]
  exact Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) w) _

theorem mixture_integrableOn_Ici (p : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (t w : ℝ) :
    IntegrableOn (fun s => ∑ i, p i * r i * Real.exp (-r i * (t+s))) (Ici w) := by
  apply integrableOn_Ici_iff_integrableOn_Ioi.mpr
  exact integrable_finset_sum Finset.univ (fun i _ => mode_integrable (hr i) (p i) t w)

/-- Exact mass after the cutoff, for an arbitrary shift of the kernel. -/
theorem mixture_integral_Ioi (p : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (t w : ℝ) :
    (∫ s in Ioi w, ∑ i, p i * r i * Real.exp (-r i * (t+s))) =
      ∑ i, p i * Real.exp (-r i * (t+w)) := by
  rw [integral_finset_sum Finset.univ (f := fun i s => p i * r i * Real.exp (-r i * (t+s)))
    (fun i _ => mode_integrable (hr i) (p i) t w)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_add, Real.exp_add, ← mul_assoc]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hr i))]
  field_simp [(hr i).ne']
  ring

theorem mixture_tail_continuous (p r : ι → ℝ) (t : ℝ) :
    Continuous (fun w => ∑ i, p i * Real.exp (-r i * (t+w))) := by
  exact continuous_finset_sum _ (fun i _ =>
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add continuous_id))))

theorem mixture_tail_tendsto_zero (p : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (t : ℝ) :
    Tendsto (fun w => ∑ i, p i * Real.exp (-r i * (t+w))) atTop (𝓝 0) := by
  have h : Tendsto (fun w : ℝ => t + w) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hsum : Tendsto (fun w => ∑ i, p i * Real.exp (-r i * (t+w))) atTop
      (𝓝 (∑ i, p i * (0 : ℝ))) := by
    refine tendsto_finset_sum _ (fun i _ => ?_)
    exact (Real.tendsto_exp_atBot.comp
      (h.const_mul_atTop_of_neg (neg_lt_zero.mpr (hr i)))).const_mul (p i)
  simpa only [mul_zero, Finset.sum_const_zero] using hsum

#print axioms mixture_integral_Ioi
#print axioms mixture_integrableOn_Ici
#print axioms mixture_tail_continuous
#print axioms mixture_tail_tendsto_zero

end SpectralMemory
end

/- Swap.lean -/
section
/-! Reversed single-switch histories for nondecreasing kernel ratios. -/

open MeasureTheory Set Filter Santos
open scoped Topology

namespace SpectralMemory

/-- At fixed initial response the sign-reversed switch minimizes the response
for every kernel whose ratio to the initial kernel is nondecreasing. -/
theorem reverse_swap_minimizes_response {g k h : ℝ → ℝ} {w : ℝ}
    (hw : 0 ≤ w)
    (hg : IntegrableOn g (Ici 0)) (hk : IntegrableOn k (Ici 0))
    (hpos : ∀ s ∈ Ici (0 : ℝ), 0 < g s)
    (hratio : MonotoneOn (fun s => k s / g s) (Ici 0))
    (hh : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hb : ∀ s ∈ Ici (0 : ℝ), |h s| ≤ 1)
    (hmass : response g h = -response g (synchronous w)) :
    -response k (synchronous w) ≤ response k h := by
  have hr : AntitoneOn (fun s => -k s / g s) (Ici 0) := by
    intro x hx y hy hxy
    simpa only [neg_div] using neg_le_neg (hratio hx hy hxy)
  have hneg : response g (fun s => -h s) = response g (synchronous w) := by
    simpa only [response, neg_mul, integral_neg, neg_neg] using congrArg Neg.neg hmass
  have hcmp := threshold_minimizes_response (k := fun s => -k s) (h := fun s => -h s)
    hw hg hk.neg hpos hr hh.neg (fun s hs => by simpa only [abs_neg] using hb s hs) hneg
  simpa only [response, neg_mul, mul_neg, neg_neg, integral_neg] using hcmp

/-- The unit-mass tail attains every required interior matching value at
a finite nonnegative waiting time. -/
theorem exists_reverse_swap {g h : ℝ → ℝ}
    (hg : IntegrableOn g (Ici 0))
    (hnorm : (∫ s in Ici (0 : ℝ), g s) = 1)
    (hc : ContinuousOn (fun w => ∫ s in Ioi w, g s) (Ici 0))
    (hl : Tendsto (fun w => ∫ s in Ioi w, g s) atTop (𝓝 0))
    (hinterior : |response g h| < 1) :
    ∃ w ≥ 0, response g h = -response g (synchronous w) := by
  let u := (1 - response g h) / 2
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hinterior
  have hu : 0 < u := by unfold u; linarith
  obtain ⟨T, hT, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hl.eventually (gt_mem_nhds hu))).exists
  have hzero : (∫ s in Ioi (0 : ℝ), g s) = 1 := by
    rw [← integral_Ici_eq_integral_Ioi, hnorm]
  have hu0 : u ≤ ∫ s in Ioi (0 : ℝ), g s := by
    rw [hzero]
    unfold u
    linarith
  obtain ⟨w, hw, hwval⟩ := intermediate_value_Icc' hT
    (hc.mono Icc_subset_Ici_self) (show u ∈ Icc (∫ s in Ioi T, g s)
      (∫ s in Ioi (0 : ℝ), g s) from ⟨le_of_lt hsmall, hu0⟩)
  refine ⟨w, hw.1, ?_⟩
  change (∫ s in Ioi w, g s) = u at hwval
  rw [synchronous_response_eq_tail hw.1 hg, hnorm, hwval]
  unfold u
  linarith

#print axioms reverse_swap_minimizes_response
#print axioms exists_reverse_swap

end SpectralMemory
end

/- Coarse.lean -/
section
/-! A two-time estimate for ordered kernels sharing a bounded input. -/

open MeasureTheory Set Santos

namespace SpectralMemory

/-- A normalized initial kernel dominates every nonnegative later kernel.
The same input enters both responses, yielding a single joint bound. -/
theorem two_time_bound {g k h : ℝ → ℝ}
    (hg : IntegrableOn g (Ici 0)) (hk : IntegrableOn k (Ici 0))
    (hk0 : ∀ s ∈ Ici (0 : ℝ), 0 ≤ k s)
    (hkg : ∀ s ∈ Ici (0 : ℝ), k s ≤ g s)
    (hnorm : (∫ s in Ici (0 : ℝ), g s) = 1)
    (hh : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hb : ∀ s ∈ Ici (0 : ℝ), |h s| ≤ 1) :
    response g h - 2 * response k h ≤ 1 := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hsμ : ∀ᵐ s ∂μ, s ∈ Ici (0 : ℝ) := ae_restrict_mem measurableSet_Ici
  have bh : ∀ᵐ s ∂μ, ‖h s‖ ≤ 1 :=
    hsμ.mono fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs
  have ihg := hg.bdd_mul' hh bh
  have ihk := hk.bdd_mul' hh bh
  have pointwise : ∀ᵐ s ∂μ, h s * g s - 2 * (h s * k s) ≤ g s := by
    filter_upwards [hsμ] with s hs
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hb s hs)
    have h₁ := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr (hkg s hs))
    have h₂ := mul_nonneg (sub_nonneg.mpr hlo) (hk0 s hs)
    nlinarith only [h₁, h₂]
  have bound := integral_mono_ae (ihg.sub (ihk.const_mul (2 : ℝ))) hg pointwise
  change (∫ s in Ici (0 : ℝ), h s * g s - 2 * (h s * k s)) ≤
    ∫ s in Ici (0 : ℝ), g s at bound
  rw [integral_sub ihg (ihk.const_mul (2 : ℝ)), integral_const_mul, hnorm] at bound
  exact bound

#print axioms two_time_bound

end SpectralMemory
end

/- Envelope.lean -/

/-! A sharp two-point bound for balanced temperature reversal. -/

noncomputable section
namespace SpectralMemory

variable {ι : Type*} [Fintype ι]

def bound (A B x y : ℝ) : ℝ := A*B*(x-y) / (A*(1+x) + B*(1+y))

/-- An affine majorant on the entire rectangle of allowed modal values. -/
theorem mode_bound {A B x y z r : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hz : -A ≤ z) (hz' : z ≤ B) (hr : y ≤ r) (hr' : r ≤ x) :
    (A*x+B*y)*z - (A+B)*(z*r) ≤ A*B*(x-y) := by
  rcases le_total 0 (A*x+B*y-(A+B)*r) with h | h
  · have h₁ := mul_le_mul_of_nonneg_right hz' h
    have h₂ := mul_le_mul_of_nonneg_left hr (mul_nonneg hb (add_nonneg ha hb))
    linarith only [h₁,h₂]
  · have h₁ := mul_le_mul_of_nonpos_right hz h
    have h₂ := mul_le_mul_of_nonneg_left hr' (mul_nonneg ha (add_nonneg ha hb))
    linarith only [h₁,h₂]

/-- The weights can include zeros. There is no restriction on the number of modes. -/
theorem finite_bound {p z r : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : ∀ i, -A ≤ z i) (hz' : ∀ i, z i ≤ B)
    (hr : ∀ i, y ≤ r i) (hr' : ∀ i, r i ≤ x) :
    min (∑ i, p i * z i) (-(∑ i, p i * (z i * r i))) ≤ bound A B x y := by
  let c := A*x+B*y
  let d := A+B
  have hc : 0 ≤ c := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)
  have hd : 0 < d := add_pos ha hb
  have H : (∑ i, (c * (p i * z i) - d * (p i * (z i * r i)))) ≤
      ∑ i, p i * (A*B*(x-y)) := by
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left
      (mode_bound ha.le hb.le (hz i) (hz' i) (hr i) (hr' i)) (hp i)
    unfold c d
    linarith only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, hs, one_mul] at H
  let u := ∑ i, p i * z i
  let v := -(∑ i, p i * (z i * r i))
  change min u v ≤ bound A B x y
  unfold bound
  rw [show A*(1+x)+B*(1+y) = c+d by unfold c d; ring]
  apply (le_div_iff₀ (add_pos_of_nonneg_of_pos hc hd)).mpr
  have H' : c * u + d * v ≤ A*B*(x-y) := by
    unfold u v
    rw [mul_neg, ← sub_eq_add_neg]
    exact H
  linarith only [H', mul_le_mul_of_nonneg_left (min_le_left u v) hc,
    mul_le_mul_of_nonneg_left (min_le_right u v) hd.le]

/-- The slow mode has weight q, the fast mode has weight 1-q.
The two signed margins are equal and attain the upper bound. -/
theorem attain {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      q*(-A) + (1-q)*B = bound A B x y ∧
      -(q*((-A)*x) + (1-q)*(B*y)) = bound A B x y := by
  have U := mul_pos ha (add_pos_of_pos_of_nonneg one_pos hx)
  have V := mul_pos hb (add_pos_of_pos_of_nonneg one_pos hy)
  have D := add_pos U V
  refine ⟨B*(1+y)/(A*(1+x)+B*(1+y)), div_pos V D, (div_lt_one D).mpr ?_, ?_, ?_⟩
  · exact lt_add_of_pos_left _ U
  · unfold bound
    field_simp
    ring
  · unfold bound
    field_simp
    ring

def relax (p rate : ι → ℝ) (s : ℝ) := ∑ i, p i * Real.exp (-rate i * s)

def swapGap (p rate : ι → ℝ) (w t : ℝ) := relax p rate t - 2 * relax p rate (t+w)

theorem swapGap_modes (p rate : ι → ℝ) (w t : ℝ) :
    swapGap p rate w t =
      ∑ i, p i * ((1-2*Real.exp (-rate i*w))*Real.exp (-rate i*t)) := by
  unfold swapGap relax
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_add, Real.exp_add]
  ring

/-- At fixed swap age w and observation time t the entire rate band
is bounded by the same two endpoint modes. -/
theorem swap_bound {p rate : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {l u w t : ℝ} (hl : ∀ i, l ≤ rate i) (hu : ∀ i, rate i ≤ u)
    (hw : 0 ≤ w) (ht : 0 ≤ t) (ha : 0 < 2*Real.exp (-l*w)-1)
    (hb : 0 < 1-2*Real.exp (-u*w)) :
    min (swapGap p rate w 0) (-swapGap p rate w t) ≤
      bound (2*Real.exp (-l*w)-1) (1-2*Real.exp (-u*w))
        (Real.exp (-l*t)) (Real.exp (-u*t)) := by
  rw [swapGap_modes, swapGap_modes]
  simp only [mul_zero, Real.exp_zero, mul_one]
  apply finite_bound hp hs ha hb (Real.exp_pos _).le (Real.exp_pos _).le
  · intro i
    linarith only [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hl i)) hw)]
  · intro i
    linarith only [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hu i)) hw)]
  · exact fun i => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hu i)) ht)
  · exact fun i => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hl i)) ht)

#print axioms swap_bound
#print axioms attain
end SpectralMemory
end

/- History.lean -/

/-! Reduction of any positive reversal to a switch and a two-rate envelope.
Time zero is the end of preparation. The argument of h is the age of an input.
-/

noncomputable section
open MeasureTheory Set Santos
namespace SpectralMemory

variable {ι : Type*} [Fintype ι]

def allowed (h : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable h (volume.restrict (Ici 0)) ∧
  ∀ s ∈ Ici (0 : ℝ), |h s| ≤ 1

def gap (p r : ι → ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  response (fun s => kernel p r (t+s)) h

def margin (p r : ι → ℝ) (h : ℝ → ℝ) (t : ℝ) :=
  min (gap p r h 0) (-gap p r h t)

def envelope (l u w t : ℝ) :=
  bound (2*Real.exp (-l*w)-1) (1-2*Real.exp (-u*w))
    (Real.exp (-l*t)) (Real.exp (-u*t))

variable {p r : ι → ℝ} {h : ℝ → ℝ} {l u w t : ℝ}

theorem swap_response (p : ι → ℝ) (hr : ∀ i, 0 < r i) (hw : 0 ≤ w) (ht : 0 ≤ t) :
    -response (fun s => kernel p r (t+s)) (synchronous w) = swapGap p r w t := by
  have H := synchronous_response_eq (g := kernel p r) (E := relax p r)
    (fun t _ => mixture_integrableOn_Ici p hr t 0)
    (fun t _ a _ => mixture_integral_Ioi p hr t a) ht hw
  rw [H, neg_sub]
  rfl

theorem kernel_mass (hs : ∑ i, p i = 1) (hr : ∀ i, 0 < r i) :
    (∫ s in Ici (0 : ℝ), kernel p r (0+s)) = 1 := by
  rw [integral_Ici_eq_integral_Ioi]
  unfold kernel
  rw [mixture_integral_Ioi p hr]
  simpa only [zero_add, mul_zero, Real.exp_zero, mul_one] using hs

theorem gap_constraint (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : ∀ i, 0 < r i) (hh : allowed h) (ht : 0 ≤ t) :
    gap p r h 0 - 2 * gap p r h t ≤ 1 := by
  refine two_time_bound (g := fun s => kernel p r (0+s)) (k := fun s => kernel p r (t+s))
    (mixture_integrableOn_Ici p hr 0 0) (mixture_integrableOn_Ici p hr t 0)
    (fun s _ => (kernel_pos hp hr hs (t+s)).le) ?_ (kernel_mass hs hr) hh.1 hh.2
  intro s _
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (add_le_add_right ht s) (neg_nonpos.mpr (hr i).le)))
    (mul_nonneg (hp i) (hr i).le)

theorem match_history (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : ∀ i, 0 < r i) (hh : allowed h) (hint : |gap p r h 0| < 1) :
    ∃ w ≥ 0, gap p r h 0 = swapGap p r w 0 ∧
      ∀ t ≥ 0, swapGap p r w t ≤ gap p r h t := by
  have he : (fun w => ∫ s in Ioi w, kernel p r (0+s)) =
      (fun w => ∑ i, p i * Real.exp (-r i * (0+w))) := by
    funext w
    exact mixture_integral_Ioi p hr 0 w
  have hg := mixture_integrableOn_Ici p hr 0 0
  obtain ⟨w, hw, hm⟩ := exists_reverse_swap (g := fun s => kernel p r (0+s)) (h := h)
    hg (kernel_mass hs hr) (by rw [he]; exact (mixture_tail_continuous p r 0).continuousOn)
    (by rw [he]; exact mixture_tail_tendsto_zero p hr 0) hint
  refine ⟨w, hw, hm.trans (swap_response p hr hw le_rfl), ?_⟩
  intro t ht
  rw [← swap_response p hr hw ht]
  apply reverse_swap_minimizes_response hw hg (mixture_integrableOn_Ici p hr t 0)
    (fun s _ => kernel_pos hp hr hs (0+s)) _ hh.1 hh.2 hm
  intro a _ b _ hab
  simpa only [zero_add, add_comm t] using kernel_ratio_monotone hp hr hs ht hab

/-- Any positive balanced reversal forces both signs among the switch coefficients. -/
theorem signs (hp : ∀ i, 0 ≤ p i) (hl : ∀ i, l ≤ r i) (hu : ∀ i, r i ≤ u)
    (hw : 0 ≤ w) (hi : 0 < swapGap p r w 0) (hf : swapGap p r w t < 0) :
    0 < 2*Real.exp (-l*w)-1 ∧ 0 < 1-2*Real.exp (-u*w) := by
  rw [swapGap_modes] at hi hf
  constructor
  · by_contra! hn
    apply (not_le.mpr hf)
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hp i)
    apply mul_nonneg _ (Real.exp_pos _).le
    linarith only [hn, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hl i)) hw)]
  · by_contra! hn
    apply (not_le.mpr hi)
    apply Finset.sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hp i)
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    linarith only [hn, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hu i)) hw)]

/-- For any bounded preparation with a reversal, a single waiting time w
reduces the bound to a formula involving only the band endpoints. -/
theorem band_reduction (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : ∀ i, 0 < r i) (hl : ∀ i, l ≤ r i) (hu : ∀ i, r i ≤ u)
    (hh : allowed h) (ht : 0 ≤ t) (hm : 0 < margin p r h t) :
    ∃ w ≥ 0, 0 < 2*Real.exp (-l*w)-1 ∧ 0 < 1-2*Real.exp (-u*w) ∧
      margin p r h t ≤ envelope l u w t := by
  obtain ⟨hi,hf⟩ := lt_min_iff.mp hm
  have hint : |gap p r h 0| < 1 := by
    rw [abs_of_pos hi]
    linarith only [gap_constraint hp hs hr hh ht, hf]
  obtain ⟨w,hw,h₀,hfut⟩ := match_history hp hs hr hh hint
  obtain ⟨ha,hb⟩ := signs hp hl hu hw (hi.trans_eq h₀)
    ((hfut t ht).trans_lt (neg_pos.mp hf))
  refine ⟨w,hw,ha,hb,?_⟩
  unfold margin
  rw [h₀]
  exact (min_le_min le_rfl (neg_le_neg (hfut t ht))).trans (swap_bound hp hs hl hu hw ht ha hb)

#print axioms band_reduction
#print axioms match_history
end SpectralMemory
end

/- Sharp.lean -/
section
namespace SpectralMemory

/-- The two endpoint rates realize both margins of the envelope at once.
The index true denotes the slow mode, and false denotes the fast one. -/
theorem swap_attain {l u w t : ℝ} (ha : 0 < 2*Real.exp (-l*w)-1)
    (hb : 0 < 1-2*Real.exp (-u*w)) :
    ∃ p : Bool → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      swapGap p (fun i : Bool => if i then l else u) w 0 =
        bound (2*Real.exp (-l*w)-1) (1-2*Real.exp (-u*w))
          (Real.exp (-l*t)) (Real.exp (-u*t)) ∧
      -swapGap p (fun i : Bool => if i then l else u) w t =
        bound (2*Real.exp (-l*w)-1) (1-2*Real.exp (-u*w))
          (Real.exp (-l*t)) (Real.exp (-u*t)) := by
  obtain ⟨q, hq, hq', h₀, ht⟩ := attain ha hb (Real.exp_pos (-l*t)).le (Real.exp_pos (-u*t)).le
  let p := fun i : Bool => if i then q else 1-q
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact sub_pos.mpr hq'
    · exact hq
  · rw [Fintype.sum_bool]
    change q + (1-q) = 1
    ring
  · rw [swapGap_modes, Fintype.sum_bool]
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [neg_sub] at h₀
    exact h₀
  · rw [swapGap_modes, Fintype.sum_bool]
    rw [neg_sub] at ht
    exact ht

#print axioms swap_attain

end SpectralMemory
end

/- Limit.lean -/
section
/-! Sharpness in the unrestricted rate band. Both times are fixed at one,
while the two positive rates approach zero and infinity respectively. -/

open Filter
open scoped Topology

namespace SpectralMemory

/-- The endpoints remain admissible along the limiting family. -/
theorem third_limits :
    Tendsto (fun n : ℝ =>
      bound (2 * Real.exp (-(n⁻¹) * 1) - 1) (1 - 2 * Real.exp (-n * 1))
        (Real.exp (-(n⁻¹) * 1)) (Real.exp (-n * 1))) atTop (𝓝 (1 / 3)) ∧
    (∀ᶠ n : ℝ in atTop, 0 < n⁻¹ ∧ n⁻¹ < n ∧
      0 < 2 * Real.exp (-(n⁻¹) * 1) - 1 ∧ 0 < 1 - 2 * Real.exp (-n * 1)) := by
  have hi : Tendsto (fun n : ℝ => n⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hx : Tendsto (fun n : ℝ => Real.exp (-(n⁻¹) * 1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, Real.exp_zero, mul_one] using
      Real.continuous_exp.continuousAt.tendsto.comp hi.neg
  have hy : Tendsto (fun n : ℝ => Real.exp (-n * 1)) atTop (𝓝 0) := by
    simpa only [mul_one] using Real.tendsto_exp_neg_atTop_nhds_zero
  have ha : Tendsto (fun n : ℝ => 2 * Real.exp (-(n⁻¹) * 1) - 1) atTop (𝓝 1) := by
    convert (hx.const_mul 2).sub_const 1 using 2
    norm_num
  have hb : Tendsto (fun n : ℝ => 1 - 2 * Real.exp (-n * 1)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (hy.const_mul 2).const_sub 1
  constructor
  · have num := (ha.mul hb).mul (hx.sub hy)
    have den := (ha.mul (hx.const_add 1)).add (hb.mul (hy.const_add 1))
    unfold bound
    convert num.div den (by norm_num) using 2
    norm_num
  · filter_upwards [eventually_gt_atTop (1 : ℝ), ha.eventually (lt_mem_nhds zero_lt_one),
      hb.eventually (lt_mem_nhds zero_lt_one)] with n hn ha' hb'
    exact ⟨inv_pos.mpr (zero_lt_one.trans hn), (inv_lt_one_of_one_lt₀ hn).trans hn, ha', hb'⟩

/-- Every proposed upper bound below one third fails for a finite two-mode band. -/
theorem approach_third {b : ℝ} (hb : b < 1 / 3) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ 0 < 2 * Real.exp (-l * 1) - 1 ∧
      0 < 1 - 2 * Real.exp (-u * 1) ∧
      b < bound (2 * Real.exp (-l * 1) - 1) (1 - 2 * Real.exp (-u * 1))
        (Real.exp (-l * 1)) (Real.exp (-u * 1)) := by
  obtain ⟨n, ⟨hl, hlu, hA, hB⟩, h⟩ :=
    (third_limits.2.and (third_limits.1.eventually (lt_mem_nhds hb))).exists
  exact ⟨n⁻¹, n, hl, hlu, hA, hB, h⟩

#print axioms third_limits
#print axioms approach_third

end SpectralMemory
end

/- Theorems.lean -/

/-! Sharp balanced reversal bounds for finite mixtures with positive rates.
The upper bound quantifies over every bounded measurable preparation.
For sharpness even two modes and one switch suffice. -/

noncomputable section
open MeasureTheory Set Santos
namespace SpectralMemory

def switched (w s : ℝ) := -synchronous w s

theorem switched_allowed (w : ℝ) : allowed (switched w) := by
  have hm : Measurable (synchronous w) :=
    Measurable.piecewise measurableSet_Iic measurable_const measurable_const
  refine ⟨hm.neg.aestronglyMeasurable, ?_⟩
  intro s _
  unfold switched synchronous
  split <;> simp

theorem switched_gap {ι : Type*} [Fintype ι] (p : ι → ℝ) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    gap p r (switched w) t = swapGap p r w t := by
  rw [← swap_response p hr hw ht]
  simp only [gap, response, switched, neg_mul, integral_neg]

def endpoints (l u : ℝ) (i : Bool) := if i then l else u

/-- Each admissible point of the envelope is an actual two-mode response. -/
theorem realize_envelope {l u w t : ℝ} (hl : 0 < l) (hu : l < u)
    (hw : 0 ≤ w) (ht : 0 ≤ t)
    (ha : 0 < 2*Real.exp (-l*w)-1) (hb : 0 < 1-2*Real.exp (-u*w)) :
    ∃ p : Bool → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      gap p (endpoints l u) (switched w) 0 = envelope l u w t ∧
      -gap p (endpoints l u) (switched w) t = envelope l u w t := by
  have hr : ∀ i, 0 < endpoints l u i := by
    intro i
    cases i
    · exact hl.trans hu
    · exact hl
  obtain ⟨p,hp,hs,hi,hf⟩ := swap_attain (t := t) ha hb
  refine ⟨p,hp,hs,?_,?_⟩
  · rw [switched_gap p hr hw le_rfl]
    exact hi
  · rw [switched_gap p hr hw ht]
    exact hf

/-- The two endpoints and one bath switch can match or exceed any
positive balanced margin in the band at the same observation time. -/
theorem endpoint_dominance {ι : Type*} [Fintype ι] {p r : ι → ℝ}
    {l u t : ℝ} {h : ℝ → ℝ} (hl : 0 < l) (hu : l < u)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hlo : ∀ i, l ≤ r i) (hhi : ∀ i, r i ≤ u)
    (hh : allowed h) (ht : 0 ≤ t) (hm : 0 < margin p r h t) :
    ∃ w ≥ 0, ∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i) = 1 ∧
      allowed (switched w) ∧
      margin p r h t ≤ margin q (endpoints l u) (switched w) t ∧
      margin q (endpoints l u) (switched w) t = envelope l u w t := by
  obtain ⟨w,hw,ha,hb,hm'⟩ := band_reduction hp hs (fun i => hl.trans_le (hlo i))
    hlo hhi hh ht hm
  obtain ⟨q,hq,hqs,hi,hf⟩ := realize_envelope hl hu hw ht ha hb
  have he : margin q (endpoints l u) (switched w) t = envelope l u w t := by
    unfold margin
    rw [hi, hf, min_self]
  exact ⟨w,hw,q,hq,hqs,switched_allowed w,hm'.trans_eq he.symm,he⟩

theorem bound_lt_third {A B x y : ℝ} (ha : 0 < A) (hb : 0 < B)
    (ha' : A ≤ 1) (hb' : B < 1) (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 < y) :
    bound A B x y < 1/3 := by
  have D := add_pos (mul_pos ha (add_pos one_pos hx)) (mul_pos hb (add_pos one_pos hy))
  unfold bound
  apply (div_lt_div_iff₀ D (by norm_num : (0 : ℝ) < 3)).mpr
  have h₁ : A*B*x < A*x := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right ha hb') hx
  have h₂ : A*B*x < A := h₁.trans_le (mul_le_of_le_one_right ha.le hx')
  have h₃ : A*B*x ≤ B := (mul_le_of_le_one_right (mul_pos ha hb).le hx').trans
    (mul_le_of_le_one_left hb.le ha')
  linarith only [h₁,h₂,h₃,mul_pos hb hy,mul_pos (mul_pos ha hb) hy]

/-- No finite positive spectrum can realize the universal ceiling. -/
theorem strict_third {ι : Type*} [Fintype ι] {p r : ι → ℝ}
    {t : ℝ} {h : ℝ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hr : ∀ i, 0 < r i) (hh : allowed h) (ht : 0 ≤ t) :
    margin p r h t < 1/3 := by
  by_cases hm : 0 < margin p r h t
  · have hu : ∀ i, r i ≤ ∑ j, r j := fun i =>
      Finset.single_le_sum (fun j _ => (hr j).le) (Finset.mem_univ i)
    obtain ⟨w,_,ha,hb,hm'⟩ := band_reduction hp hs hr (fun i => (hr i).le) hu hh ht hm
    refine hm'.trans_lt (bound_lt_third ha hb ?_ ?_ (Real.exp_pos _) ?_ (Real.exp_pos _))
    · simp
      norm_num
    · linarith only [Real.exp_pos (-(∑ j, r j)*w)]
    · simp
  · exact (le_of_not_gt hm).trans_lt (by norm_num)

/-- Even with w = t = 1, two finite positive rates suffice to defeat
every proposed universal upper bound below one third. -/
theorem optimal_constant {b : ℝ} (hb : b < 1/3) :
    ∃ p r : Bool → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, 0 < r i) ∧ allowed (switched 1) ∧ b < margin p r (switched 1) 1 := by
  obtain ⟨l,u,hl,hu,hA,hB,hb'⟩ := approach_third hb
  obtain ⟨p,hp,hs,hi,hf⟩ := realize_envelope hl hu zero_le_one zero_le_one hA hB
  refine ⟨p,endpoints l u,hp,hs,?_,switched_allowed 1,?_⟩
  · intro i
    cases i
    · exact hl.trans hu
    · exact hl
  · unfold margin
    rw [hi,hf,min_self]
    exact hb'

#print axioms endpoint_dominance
#print axioms strict_third
#print axioms optimal_constant
end SpectralMemory
end

/- TimeRoot.lean -/
section
/-! Uniqueness of the positive critical time for the two-rate envelope. -/

open Filter Set
open scoped Topology

namespace SpectralMemory

noncomputable def timeAux (l u T : ℝ) : ℝ :=
  u * Real.exp ((l-u)*T) + (u-l) * Real.exp (-u*T)

theorem strictAnti_timeAux {l u : ℝ} (hl : 0 < l) (hlu : l < u) :
    StrictAnti (timeAux l u) := by
  have hu := hl.trans hlu
  intro x y hxy
  exact add_lt_add
    (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (sub_neg.mpr hlu))) hu)
    (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hu)))
      (sub_pos.mpr hlu))

theorem time_factor (l u T : ℝ) :
    l * Real.exp (-l*T) * (1 + Real.exp (-u*T)) -
    u * Real.exp (-u*T) * (1 + Real.exp (-l*T)) =
      Real.exp (-l*T) * (l - timeAux l u T) := by
  have h : Real.exp (-l*T) * Real.exp ((l-u)*T) = Real.exp (-u*T) := by
    rw [← Real.exp_add, show -l*T + (l-u)*T = -u*T by ring]
  unfold timeAux
  linarith only [congrArg (fun z : ℝ => u*z) h]

theorem time_root_iff (l u T : ℝ) :
    l * Real.exp (-l*T) * (1 + Real.exp (-u*T)) =
    u * Real.exp (-u*T) * (1 + Real.exp (-l*T)) ↔ timeAux l u T = l := by
  rw [← sub_eq_zero, time_factor, mul_eq_zero, or_iff_right (Real.exp_pos _).ne',
    sub_eq_zero, eq_comm]

/-- The optimal observation equation has exactly one positive solution
for any distinct, strictly positive endpoints. -/
theorem existsUnique_time_root {l u : ℝ} (hl : 0 < l) (hlu : l < u) :
    ∃! T : ℝ, 0 < T ∧ l * Real.exp (-l*T) * (1 + Real.exp (-u*T)) =
      u * Real.exp (-u*T) * (1 + Real.exp (-l*T)) := by
  have hu := hl.trans hlu
  have he {a : ℝ} (ha : a < 0) :
      Tendsto (fun t : ℝ => Real.exp (a*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  have hlim : Tendsto (timeAux l u) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((he (sub_neg.mpr hlu)).const_mul u).add ((he (neg_neg_of_pos hu)).const_mul (u-l))
  have h0 : l < timeAux l u 0 := by
    simp only [timeAux, mul_zero, Real.exp_zero, mul_one]
    linarith
  have hc : Continuous (timeAux l u) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  obtain ⟨b, hb, hb'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hl))).exists
  obtain ⟨T, hT, heq⟩ := intermediate_value_Icc' hb hc.continuousOn
    (show l ∈ Icc (timeAux l u b) (timeAux l u 0) from ⟨le_of_lt hb', h0.le⟩)
  have hpos : 0 < T := lt_of_le_of_ne hT.1 (by
    intro h
    rw [← h] at heq
    exact h0.ne heq.symm)
  refine ⟨T, ⟨hpos, (time_root_iff l u T).mpr heq⟩, ?_⟩
  intro t ht
  exact (strictAnti_timeAux hl hlu).injective (((time_root_iff l u t).mp ht.2).trans heq.symm)

#print axioms existsUnique_time_root

end SpectralMemory
end

/- Peak.lean -/
section
/-! Time optimization for the extremal value after optimizing the weights.
For each swap age the maximizing observation time is the same. -/

namespace SpectralMemory

private theorem exp_step {l u : ℝ} (hl : 0 < l) (hu : l < u) (z : ℝ) :
    u * (Real.exp (-l*z) - 1) ≤ l * (Real.exp (-u*z) - 1) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l*z))
    (Real.exp_pos (-l*z)).le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((l-u)*z))
    (Real.exp_pos (-l*z)).le
  rw [← Real.exp_add, show -l*z + l*z = 0 by ring, Real.exp_zero] at h₁
  rw [← Real.exp_add, show -l*z + (l-u)*z = -u*z by ring] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu.le),
                 mul_le_mul_of_nonneg_left h₂ hl.le]

theorem best_ratio {l u T : ℝ} (hl : 0 < l) (hu : l < u)
    (hT : l * Real.exp (-l*T) * (1+Real.exp (-u*T)) =
          u * Real.exp (-u*T) * (1+Real.exp (-l*T))) (t : ℝ) :
    (1+Real.exp (-u*T))*(1+Real.exp (-l*t)) ≤
      (1+Real.exp (-u*t))*(1+Real.exp (-l*T)) := by
  have h := mul_le_mul_of_nonneg_left (exp_step hl hu (t-T))
    (mul_nonneg (Real.exp_pos (-u*T)).le (add_nonneg zero_le_one (Real.exp_pos (-l*T)).le))
  have H := congrArg (fun a => a * (Real.exp (-l*(t-T)) - 1)) hT
  have factor (a : ℝ) : Real.exp (-a*t) = Real.exp (-a*T) * Real.exp (-a*(t-T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [factor l, factor u]
  dsimp only at H
  apply le_of_mul_le_mul_left _ hl
  linarith only [h,H]

private theorem bound_order {A B x y X Y : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : 0 < x) (hy : 0 < y) (hX : 0 < X) (hY : 0 < Y)
    (hr : (1+Y)*(1+x) ≤ (1+y)*(1+X)) : bound A B x y ≤ bound A B X Y := by
  have D := add_pos (mul_pos ha (add_pos one_pos hx)) (mul_pos hb (add_pos one_pos hy))
  have D' := add_pos (mul_pos ha (add_pos one_pos hX)) (mul_pos hb (add_pos one_pos hY))
  apply (div_le_div_iff₀ D D').mpr
  linarith only [mul_le_mul_of_nonneg_left hr (mul_pos (mul_pos ha hb) (add_pos ha hb)).le]

/-- For each admissible w the same T maximizes the envelope.
The formula concerns the envelope over spectra, not one fixed system. -/
theorem best_time {l u T w : ℝ} (hl : 0 < l) (hu : l < u)
    (hT : l * Real.exp (-l*T) * (1+Real.exp (-u*T)) =
          u * Real.exp (-u*T) * (1+Real.exp (-l*T)))
    (ha : 0 < 2*Real.exp (-l*w)-1) (hb : 0 < 1-2*Real.exp (-u*w))
    (t : ℝ) : envelope l u w t ≤ envelope l u w T :=
  bound_order ha hb (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (best_ratio hl hu hT t)

#print axioms best_time
end SpectralMemory
end

/- Window.lean -/
section
/-! Attainment of the envelope maximum in the admissible waiting interval. -/

open Set

namespace SpectralMemory

private theorem exp_half_at {r : ℝ} (hr : 0 < r) :
    2 * Real.exp (-r * (Real.log 2 / r)) = 1 := by
  rw [neg_mul, mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log two_pos,
    mul_inv_cancel₀ two_pos.ne']

/-- For any positive observation time the envelope has a positive maximum
strictly between the half-lives of the two endpoint rates. -/
theorem exists_window {l u T : ℝ} (hl : 0 < l) (hu : l < u) (ht : 0 < T) :
    ∃ w ≥ 0, 0 < 2*Real.exp (-l*w)-1 ∧ 0 < 1-2*Real.exp (-u*w) ∧
      0 < envelope l u w T ∧ ∀ a : ℝ, 0 < 2*Real.exp (-l*a)-1 →
        0 < 1-2*Real.exp (-u*a) → envelope l u a T ≤ envelope l u w T := by
  let L := Real.log 2 / u
  let R := Real.log 2 / l
  let A := fun w : ℝ => 2*Real.exp (-l*w)-1
  let B := fun w : ℝ => 1-2*Real.exp (-u*w)
  let x := Real.exp (-l*T)
  let y := Real.exp (-u*T)
  have hu0 := hl.trans hu
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLR : L < R := div_lt_div_of_pos_left hlog hl hu
  have hA : StrictAnti A := by
    intro a b hab
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_neg_of_pos hl))) two_pos) 1
  have hB : StrictMono B := by
    intro a b hab
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_neg_of_pos hu0))) two_pos) 1
  have hAR : A R = 0 := sub_eq_zero.mpr (exp_half_at hl)
  have hBL : B L = 0 := sub_eq_zero.mpr (exp_half_at hu0).symm
  have hx : 0 < 1+x := add_pos one_pos (Real.exp_pos _)
  have hy : 0 < 1+y := add_pos one_pos (Real.exp_pos _)
  have hxy : 0 < x-y := sub_pos.mpr (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_right (neg_lt_neg hu) ht))
  have hD (w : ℝ) (hw : w ∈ Icc L R) : 0 < A w*(1+x) + B w*(1+y) := by
    rcases lt_or_eq_of_le hw.1 with hs | hs
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (hAR.symm.trans_le (hA.antitone hw.2)) hx.le)
        (mul_pos (hBL.symm.trans_lt (hB hs)) hy)
    · subst w
      rw [hBL, zero_mul, add_zero]
      exact mul_pos (hAR.symm.trans_lt (hA hLR)) hx
  have cA : Continuous A :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).sub continuous_const
  have cB : Continuous B :=
    continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  have hc : ContinuousOn (fun w => envelope l u w T) (Icc L R) :=
    ((cA.mul cB).mul (continuous_const (y := x-y))).continuousOn.div
      ((cA.mul (continuous_const (y := 1+x))).add
        (cB.mul (continuous_const (y := 1+y)))).continuousOn
      (fun w hw => (hD w hw).ne')
  obtain ⟨m, hLm, hmR⟩ := exists_between hLR
  have hm : m ∈ Icc L R := ⟨hLm.le, hmR.le⟩
  have hmid : 0 < envelope l u m T :=
    div_pos (mul_pos (mul_pos (hAR.symm.trans_lt (hA hmR))
      (hBL.symm.trans_lt (hB hLm))) hxy) (hD m hm)
  obtain ⟨w, hw, hbest⟩ := isCompact_Icc.exists_isMaxOn ⟨m, hm⟩ hc
  have hpos : 0 < envelope l u w T := hmid.trans_le (hbest hm)
  have hwA : 0 < A w := by
    refine lt_of_le_of_ne (hAR.symm.trans_le (hA.antitone hw.2)) ?_
    intro hz
    change 0 < bound (A w) (B w) x y at hpos
    simp [bound, ← hz] at hpos
  have hwB : 0 < B w := by
    refine lt_of_le_of_ne (hBL.symm.trans_le (hB.monotone hw.1)) ?_
    intro hz
    change 0 < bound (A w) (B w) x y at hpos
    simp [bound, ← hz] at hpos
  refine ⟨w, (div_pos hlog hu0).le.trans hw.1, hwA, hwB, hpos, ?_⟩
  intro a ha hb
  have hLa : L < a := hB.lt_iff_lt.mp (hBL.trans_lt hb)
  have haR : a < R := hA.lt_iff_lt.mp (hAR.trans_lt ha)
  exact hbest (show a ∈ Icc L R from ⟨hLa.le, haR.le⟩)

#print axioms exists_window

end SpectralMemory
end

/- Optimum.lean -/
section
/-! The exact band-limited optimization theorem. T is chosen from the rates
alone. Both the optimal history and the two-rate law exist before a
competitor's number of modes, weights, rates, history or time is chosen. -/

namespace SpectralMemory

open Set

/-- The extremal two-rate example crosses exactly once, even though
competing histories have no constraint on how many times they cross. -/
theorem single_crossing {l u w T : ℝ} {q : Bool → ℝ}
    (hl : 0 < l) (hu : l < u) (hw : 0 ≤ w) (ht : 0 < T)
    (hq : ∀ i, 0 < q i) (hb : 0 < 1-2*Real.exp (-u*w))
    (hi : 0 < gap q (endpoints l u) (switched w) 0)
    (hf : gap q (endpoints l u) (switched w) T < 0) :
    ∃! s : ℝ, 0 < s ∧ gap q (endpoints l u) (switched w) s = 0 := by
  have hr : ∀ i, 0 < endpoints l u i := by
    intro i
    cases i
    · exact hl.trans hu
    · exact hl
  let a := q true * (1-2*Real.exp (-l*w))
  let b := q false * (1-2*Real.exp (-u*w))
  let f := fun s : ℝ => a + b * Real.exp ((l-u)*s)
  have eq (s : ℝ) (hs : 0 ≤ s) :
      gap q (endpoints l u) (switched w) s = Real.exp (-l*s) * f s := by
    rw [switched_gap q hr hw hs, swapGap_modes, Fintype.sum_bool]
    have fac : Real.exp (-u*s) = Real.exp (-l*s)*Real.exp ((l-u)*s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [endpoints, Bool.false_eq_true, if_false, if_true, fac, f, a, b]
    ring
  have hm : StrictAnti f := by
    intro x y hxy
    exact add_lt_add_left (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (sub_neg.mpr hu)))
      (mul_pos (hq false) hb)) a
  have hc : Continuous f := continuous_const.add (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  rw [eq 0 le_rfl, mul_zero, Real.exp_zero, one_mul] at hi
  rw [eq T ht.le] at hf
  have hneg : f T < 0 := neg_of_mul_neg_right hf (Real.exp_pos _).le
  obtain ⟨s,hs,hfs⟩ := intermediate_value_Icc' ht.le hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f T) (f 0) from ⟨hneg.le,hi.le⟩)
  have hsp : 0 < s := hm.lt_iff_lt.mp (hfs.trans_lt hi)
  refine ⟨s,⟨hsp,by rw [eq s hs.1,hfs,mul_zero]⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  rw [eq z hz.le, mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at hz'
  exact hm.injective (hz'.trans hfs.symm)

theorem global_band_optimum {l u : ℝ} (hl : 0 < l) (hu : l < u) :
    ∃ T > 0, l * Real.exp (-l*T) * (1 + Real.exp (-u*T)) =
          u * Real.exp (-u*T) * (1 + Real.exp (-l*T)) ∧
    ∃ w ≥ 0, 0 < 2*Real.exp (-l*w)-1 ∧ 0 < 1-2*Real.exp (-u*w) ∧
    ∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i) = 1 ∧ allowed (switched w) ∧
      0 < envelope l u w T ∧ margin q (endpoints l u) (switched w) T = envelope l u w T ∧
      (∃! s : ℝ, 0 < s ∧ gap q (endpoints l u) (switched w) s = 0) ∧
      ∀ {ι : Type} [Fintype ι] (p r : ι → ℝ) (h : ℝ → ℝ) (t : ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, l ≤ r i) → (∀ i, r i ≤ u) →
      allowed h → 0 ≤ t → margin p r h t ≤ envelope l u w T := by
  obtain ⟨T,⟨hT,he⟩,_⟩ := existsUnique_time_root hl hu
  obtain ⟨w,hw,ha,hb,hpos,hopt⟩ := exists_window hl hu hT
  obtain ⟨q,hq,hs,hi,hf⟩ := realize_envelope hl hu hw hT.le ha hb
  refine ⟨T,hT,he,w,hw,ha,hb,q,hq,hs,switched_allowed w,hpos,?_,?_,?_⟩
  · unfold margin
    rw [hi,hf,min_self]
  · exact single_crossing hl hu hw hT hq hb (hpos.trans_eq hi.symm)
      (neg_pos.mp (hpos.trans_eq hf.symm))
  intro ι inst p r h t hp hsum hlo hhi hh ht
  rcases le_or_gt (margin p r h t) 0 with hm | hm
  · exact hm.trans hpos.le
  obtain ⟨a,_,hA,hB,hbound⟩ := band_reduction hp hsum (fun i => hl.trans_le (hlo i))
    hlo hhi hh ht hm
  exact hbound.trans ((best_time hl hu he hA hB t).trans (hopt a hA hB))

#print axioms global_band_optimum
#print axioms existsUnique_time_root
#print axioms strict_third
#print axioms optimal_constant
end SpectralMemory
end
