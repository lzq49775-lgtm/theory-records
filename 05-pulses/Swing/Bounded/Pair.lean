import Swing.Bounded.Variation
import Swing.Bounded.Upper

/-! Two admissible finite networks with a shared record. The common
supplementary branch enforces the amplitude floor even when the signs
of the transported masses change. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Cycle.Bounded

variable {n : ℕ} {z : Point} {d M L j m h : ℝ}

theorem split (hn : 3 ≤ n) (hz : regular z) (d j m : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/2)) :
    ∃ A B : Net, amplitude A - amplitude B = 2*j+4*d ∧
      amplitude B = negative n z d j m h ∧
      ∀ k < n, reading A k - reading B k = 4*d-(-2*m)*(-1:ℝ)^k := by
  let u := fun i => if i ∈ path n then pole n z h i else 1/2
  let w := signed n z d j m h
  let f := fun i => (|w i|+w i)/2
  let g := fun i => (|w i|-w i)/2
  have hu (i : ℕ) : u i ∈ OpenUnit := by
    unfold u
    split
    next hi => exact physical hn hz hi hh
    next => constructor <;> norm_num
  have hf (i : ℕ) : 0 ≤ f i := by
    unfold f
    linarith only [neg_le_abs (w i)]
  have hg (i : ℕ) : 0 ≤ g i := div_nonneg (sub_nonneg.mpr (le_abs_self _)) (by norm_num)
  obtain ⟨A,ha1,ha2⟩ := mixture (path n) u f hu hf
  obtain ⟨B,hb1,hb2⟩ := mixture (path n) u g hu hg
  refine ⟨A,B,?_,hb1,?_⟩
  · rw [ha1,hb1,← Finset.sum_sub_distrib,← mass hn hz d j m h]
    exact Finset.sum_congr rfl fun i _ => by unfold f g w; ring
  intro k hk
  rw [ha2,hb2,← Finset.sum_sub_distrib,← prescribed hn hz d j m hh hk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [u,if_pos hi,f,g,w]
  ring

theorem common {A B : Net} (hd : 0 ≤ d) (hm : 0 ≤ m) (hm' : m ≤ M)
    (hr : ∀ k < n, reading A k - reading B k = 4*d-(-2*m)*(-1:ℝ)^k) :
    ∃ t, sees n d M A t ∧ sees n d M B t := by
  let t := fun k : ℕ => temperature B k + m*(k:ℝ) - d*(-1:ℝ)^k
  have h (k : ℕ) : |d*(-1:ℝ)^k| = d := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg hd]
  refine ⟨t,⟨-2*d,-m,by rwa [abs_neg,abs_of_nonneg hm],?_⟩,
    ⟨0,m,by rwa [abs_of_nonneg hm],?_⟩⟩
  · intro k hk
    have e : t k - (-2*d + -m*(k:ℝ) + temperature A k) = d*(-1:ℝ)^k := by
      unfold t
      linarith only [Drift.displacement hr k hk]
    rw [e,h]
  · intro k _
    rw [show t k - (0+m*(k:ℝ)+temperature B k) = -(d*(-1:ℝ)^k) by unfold t; ring,
      abs_neg,h]

theorem experiments (hn : 3 ≤ n) (hc : Conditions n d M j z m)
    (hd : 0 ≤ d) (L : ℝ) (hh : h ∈ Ioo (0:ℝ) (1/2)) :
    ∃ A B t, sees n d M A t ∧ sees n d M B t ∧
      amplitude A-amplitude B=2*j+4*d ∧ amplitude B=max L (negative n z d j m h) := by
  obtain ⟨A,B,h1,h2,h3⟩ := Bounded.split hn hc.reg d j m hh
  let w := max L (amplitude B) - amplitude B
  have hw : 0 ≤ w := sub_nonneg.mpr (le_max_right _ _)
  obtain ⟨R,hR,_⟩ := atom (show (1/2:ℝ) ∈ OpenUnit by constructor <;> norm_num) hw
  have hs : ∀ k < n, reading (A++R) k - reading (B++R) k = 4*d-(-2*m)*(-1:ℝ)^k := by
    intro k hk
    rw [reading_add,reading_add,add_sub_add_right_eq_sub,h3 k hk]
  obtain ⟨t,ha,hb⟩ := common hd hc.lo hc.hi hs
  refine ⟨_,_,t,ha,hb,?_,?_⟩
  · rw [amplitude_add,amplitude_add,add_sub_add_right_eq_sub,h1]
  rw [amplitude_add,hR,← h2]
  unfold w
  ring

end PulseThermal.Swing.Cycle.Bounded
