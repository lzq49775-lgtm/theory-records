import Swing.DriftBalance
import Swing.DriftPair
import Swing.DriftEven

/-! Sharp relative recovery with both unbounded affine drift and bounded
endpoint error. The odd-length lower bound uses an attained physical
pair. The angle equation needs existence, not a numerical root oracle. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Drift

variable {n : ℕ} {a d w l r : ℝ} {F : Est n}

theorem experiments (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioo 0 (gap n))
    (hd : 0 ≤ d) (hw : 0 < w) (he : equation n d w a = 0) :
    ∃ A B t, sees n d A t ∧ sees n d B t ∧ amplitude B = w ∧ w < amplitude A ∧
      ((curve n a).eval 1-1) * (amplitude A - w) = 2*(w+margin (curve n a) d) := by
  let p := curve n a
  have hp : Admissible n p := odd_ok hn ho ha
  let s := stretch p d w
  have hs : 0 < s := stretch_pos hp hd hw
  have h₁ : s * (p.eval 1-1) = 2*(w+2*d*(1-p.eval 0)) := stretch_eq hp d w
  have h₂ : s * excess n a = 4*d := calibrated hn ho ha he
  obtain ⟨A,B,hA,hB,hr⟩ := spectra hn ho ha
  have h₃ : s * amplitude B = w := by
    change amplitude A + amplitude B = p.eval 1 + excess n a * p.eval 0 at hB
    linarith only [congrArg (fun z => s*z) hA,congrArg (fun z => s*z) hB,
      h₁,h₂,congrArg (fun z => p.eval 0*z) h₂]
  have h₄ : s * amplitude A - w = s+4*d := by
    linarith only [congrArg (fun z => s*z) hA,h₂,h₃]
  have hh (k : ℕ) (hk : k < n) :
      reading (scale s A) k - reading (scale s B) k = 4*d-(s*mult n a n)*(-1:ℝ)^k := by
    rw [reading_scale _ hs.le,reading_scale _ hs.le,← mul_sub,hr k hk,mul_sub,h₂,mul_assoc]
  obtain ⟨t,hU,hV⟩ := common hd hh
  refine ⟨_,_,t,hU,hV,?_,?_,?_⟩
  · rw [amplitude_scale _ hs.le,h₃]
  · rw [amplitude_scale _ hs.le]
    linarith only [h₄,hs,hd]
  · rw [amplitude_scale _ hs.le,h₄]
    change (p.eval 1-1)*(s+4*d) = 2*(w+margin p d)
    rw [margin]
    linarith only [h₁]

theorem lower (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioo 0 (gap n))
    (hd : 0 ≤ d) (hw : 0 < w) (hl : l ≤ w) (he : equation n d w a = 0)
    (hs : safe n d l r F) : radius (curve n a) d w ≤ r := by
  obtain ⟨A,B,t,hU,hV,hB,hA,h⟩ := experiments hn ho ha hd hw he
  have hp := odd_ok hn ho ha
  have hu := (abs_le.mp (hs A (hw.trans hA) (hl.trans hA.le) t hU)).1
  have hv := (abs_le.mp (hs B (by rwa [hB]) (by rwa [hB]) t hV)).2
  rw [hB] at hv
  have hpair : amplitude A - w ≤ r*(amplitude A+w) := by linarith only [hu,hv]
  have hsum : ((curve n a).eval 1-1)*(amplitude A+w) =
      2*((curve n a).eval 1*w+margin (curve n a) d) := by linarith only [h]
  rw [radius,div_le_iff₀ (den_pos hp hd hw)]
  linarith only [mul_le_mul_of_nonneg_left hpair (sub_nonneg.mpr hp.large.le),
    h,congrArg (fun z => r*z) hsum]

theorem odd_optimal (hn : 3 ≤ n) (ho : Odd n) (hd : 0 ≤ d) (hl : 0 < l) :
    (∃ a ∈ Ioo 0 (gap n), equation n d l a = 0) ∧
    ∀ a ∈ Ioo 0 (gap n), equation n d l a = 0 →
      solves n d l (radius (curve n a) d l) (rule n (curve n a) d l) := by
  refine ⟨exists_root hn ho hd hl,?_⟩
  intro a ha he
  exact ⟨upper (odd_ok hn ho ha) hd hl (Or.inl le_rfl),
    fun _ _ hf => lower hn ho ha hd hl le_rfl he hf⟩

theorem odd_exact (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioo 0 (gap n))
    (he : equation n 0 1 a = 0) :
    solves n 0 0 (1/(curve n a).eval 1) (fun x => sumUp (curve n a) x / (curve n a).eval 1) := by
  have h : solves n 0 0 (radius (curve n a) 0 1) (rule n (curve n a) 0 1) :=
    ⟨upper (odd_ok hn ho ha) le_rfl zero_lt_one (Or.inr rfl),
      fun _ _ hf => lower hn ho ha le_rfl zero_lt_one zero_le_one he hf⟩
  unfold rule at h
  simpa only [radius,margin,mul_zero,zero_mul,mul_one,one_mul,add_zero] using h

end PulseThermal.Swing.Cycle.Drift
