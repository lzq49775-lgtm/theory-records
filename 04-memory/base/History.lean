import Kernel
import Swap
import Tail
import Envelope
import Coarse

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
