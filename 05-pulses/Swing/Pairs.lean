import Swing.Nodes

/-! Exact, finite positive thermal networks from the signed interpolation
measure. No infinite time constant is used in the lower bound. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Cycle

variable {n : ℕ} {h c t : ℝ}

theorem mixture (s : Finset ℕ) (u w : ℕ → ℝ) (hu : ∀ i, u i ∈ OpenUnit)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ L : Net, amplitude L = ∑ i ∈ s, w i ∧
      ∀ k, reading L k = ∑ i ∈ s, w i*shape k (u i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp [amplitude],by simp [reading]⟩
  | @insert i s hi ih =>
    obtain ⟨A,ha,hk⟩ := atom (hu i) (hw i)
    obtain ⟨B,hb,hl⟩ := ih
    refine ⟨A++B,?_,?_⟩
    · rw [amplitude,response_append,Finset.sum_insert hi,← hb,← ha]; rfl
    · intro k
      rw [reading,response_append,Finset.sum_insert hi,← hk,← hl]
      rfl

theorem pair (hn : 0 < n) (hh : h ∈ Ioo (0:ℝ) (1/2)) :
    ∃ A B : Net, amplitude A = (H n (outside h)+1)/2 ∧
      amplitude B = (H n (outside h)-1)/2 ∧ ∀ k < n, reading A k = reading B k := by
  let w := multiplier n (outside h)
  let a := fun i => (|w i|+w i)/2
  let b := fun i => (|w i|-w i)/2
  have ha (i : ℕ) : 0 ≤ a i := by
    unfold a
    linarith only [neg_le_abs (w i)]
  have hb (i : ℕ) : 0 ≤ b i := div_nonneg (sub_nonneg.mpr (le_abs_self _)) (by norm_num)
  obtain ⟨A,hA,ra⟩ := mixture (path n) (location n h) a (inward hh n) ha
  obtain ⟨B,hB,rb⟩ := mixture (path n) (location n h) b (inward hh n) hb
  refine ⟨A,B,?_,?_,?_⟩
  · simp only [hA,a,w,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,weight_total hn,
      weight_variation hn (outside_one hh)]
  · simp only [hB,b,w,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,weight_total hn,
      weight_variation hn (outside_one hh)]
  · intro k hk
    rw [ra,rb,← sub_eq_zero,← Finset.sum_sub_distrib]
    exact Eq.trans (Finset.sum_congr rfl (fun _ _ => by unfold a b w; ring))
      (cancellation hn hh hk)

theorem H_large (hn : 0 < n) (hc : 1 ≤ c) : 1 < H n c := by
  cases n with
  | zero => contradiction
  | succ n => linarith [(H_grows hc n).1,(H_grows hc n).2]

theorem amplitude_scale (A : Net) (ht : 0 ≤ t) : amplitude (scale t A) = t * amplitude A := by
  rw [amplitude,response_scale,max_eq_left ht,amplitude]

theorem reading_scale (A : Net) (ht : 0 ≤ t) (k : ℕ) : reading (scale t A) k = t*reading A k := by
  rw [reading,response_scale,max_eq_left ht,reading]

theorem amplitude_add (A B : Net) : amplitude (A++B) = amplitude A + amplitude B :=
  response_append _ _ _

theorem reading_add (A B : Net) (k : ℕ) : reading (A++B) k = reading A k + reading B k :=
  response_append _ _ _

end PulseThermal.Swing.Cycle
