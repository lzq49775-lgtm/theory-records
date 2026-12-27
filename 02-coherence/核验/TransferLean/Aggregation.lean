import Transfer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace RingTransfer
open Finset
variable {ι : Type*} [Fintype ι] {G : Geometry ι} {a j l : Arm ι} {W D σ t b : ℝ}

/-- A finite positive-current decomposition. W is signed here, as in
Five.Bridge.W. The D inequality allows zero-current edges to contribute.
The last field supplies the per-cycle lower bound from (4). -/
structure Decomposition (G : Geometry ι) (W D σ : ℝ) where
  weight : ι → ℝ
  oriented : ι → ℝ
  d : ι → ℝ
  entropy : ι → ℝ
  weight_pos : ∀ c, 0 < weight c
  d_nn : ∀ c, 0 ≤ d c
  entropy_pos : ∀ c, 0 < entropy c
  absolute : ∀ c, G.area c = |oriented c|
  current : (∑ c, weight c * oriented c) = W
  energy : (∑ c, weight c * d c) ≤ D
  total : (∑ c, weight c * entropy c) = σ
  lower : ∀ c, 0 < G.area c → ∀ b, 0 < b →
    G.area c * G.cost c b ≤ entropy c + b*d c

variable (P : Decomposition G W D σ)

theorem absolute_sum : |W| ≤ ∑ c, P.weight c * G.area c := by
  refine (congrArg abs P.current.symm).trans_le ?_
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun c _ => ?_)
  rw [abs_mul,abs_of_pos (P.weight_pos c),P.absolute]

theorem orientation (h : |W| = ∑ c, P.weight c * G.area c) :
    (∀ c, P.oriented c = G.area c) ∨ (∀ c, -P.oriented c = G.area c) := by
  rcases le_total 0 W with hw | hw
  · left
    rw [abs_of_nonneg hw] at h
    have h := P.current.trans h
    have le (c : ι) (_ : c ∈ univ) : P.weight c * P.oriented c ≤ P.weight c * G.area c := by
      rw [P.absolute]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (P.weight_pos c).le
    exact fun c => mul_left_cancel₀ (P.weight_pos c).ne'
      ((sum_eq_sum_iff_of_le le).mp h c (mem_univ _))
  right
  rw [abs_of_nonpos hw] at h
  have h := (congrArg Neg.neg P.current).trans h
  rw [← sum_neg_distrib] at h
  simp_rw [← mul_neg] at h
  have le (c : ι) (_ : c ∈ univ) : P.weight c * -P.oriented c ≤ P.weight c * G.area c := by
    rw [P.absolute]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (P.weight_pos c).le
  exact fun c => mul_left_cancel₀ (P.weight_pos c).ne'
    ((sum_eq_sum_iff_of_le le).mp h c (mem_univ _))

/-- The first equality is the absence of a D contribution from leftover
traffic. The last two equalities record sharpness at the geometric and
physical stages separately. A single arm a is fixed for the entire sum. -/
def Saturated (a : Arm ι) (t b : ℝ) : Prop :=
  (∑ c, P.weight c * P.d c) = D ∧
  ((∀ c, P.oriented c = G.area c) ∨ (∀ c, -P.oriented c = G.area c)) ∧
  ∀ c, 0 < G.area c ∧ a.standard c ∧ a.F t + b*t = G.cost c b ∧
    G.area c * G.cost c b = P.entropy c + b*P.d c

theorem per_cycle (hs : Supports G a t b) (c : ι) :
    G.area c * (a.F t + b*t) ≤ P.entropy c + b*P.d c ∧
    (G.area c * (a.F t + b*t) = P.entropy c + b*P.d c →
      0 < G.area c ∧ a.standard c ∧ a.F t + b*t = G.cost c b ∧
        G.area c * G.cost c b = P.entropy c + b*P.d c) := by
  have hn : 0 ≤ G.area c := by rw [P.absolute]; exact abs_nonneg _
  rcases hn.eq_or_lt with hz | ha
  · have hpos := add_pos_of_pos_of_nonneg (P.entropy_pos c) (mul_nonneg hs.1.le (P.d_nn c))
    rw [← hz,zero_mul]
    exact ⟨hpos.le,fun e => (hpos.ne e).elim⟩
  obtain ⟨h₁,hreg⟩ := hs.2 c ha
  have h₂ := mul_le_mul_of_nonneg_left h₁ ha.le
  have h₃ := P.lower c ha b hs.1
  refine ⟨h₂.trans h₃,fun e => ?_⟩
  have he := mul_left_cancel₀ ha.ne' (le_antisymm h₂ (h₃.trans_eq e.symm))
  exact ⟨ha,hreg he,he,le_antisymm h₃ (e.symm.trans_le h₂)⟩

theorem aggregate (hs : Supports G a t b) (ht : t*|W| = D) (hpos : 0 < a.F t + b*t) :
    |W| * a.F t ≤ σ ∧ (|W| * a.F t = σ → Saturated P a t b) := by
  let C := a.F t + b*t
  have h₁ := mul_le_mul_of_nonneg_right (absolute_sum P) hpos.le
  have step (c : ι) (_ : c ∈ univ) :
      P.weight c * (G.area c * C) ≤ P.weight c * (P.entropy c + b * P.d c) :=
    mul_le_mul_of_nonneg_left (per_cycle P hs c).1 (P.weight_pos c).le
  have hL : (∑ c, P.weight c * G.area c) * C = ∑ c, P.weight c * (G.area c * C) := by
    rw [sum_mul]
    exact sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  have hR : (∑ c, P.weight c * (P.entropy c + b * P.d c)) =
      σ + b*(∑ c, P.weight c * P.d c) := by
    simp_rw [mul_add,mul_left_comm (P.weight _) b,sum_add_distrib,← mul_sum,P.total]
  have h₂ := (hL.trans_le (sum_le_sum step)).trans_eq hR
  have h₃ := add_le_add_left (mul_le_mul_of_nonneg_left P.energy hs.1.le) σ
  have hid : |W| * C = |W| * a.F t + b*D := by
    dsimp [C]
    rw [← ht]
    ring
  have hchain : |W| * C ≤ σ + b*D := h₁.trans (h₂.trans h₃)
  refine ⟨by linarith only [hchain,hid],fun e => ?_⟩
  have he : |W| * C = σ + b*D := by rw [hid,e]
  have hm : (∑ c, P.weight c * G.area c) * C = σ + b*(∑ c, P.weight c * P.d c) :=
    le_antisymm h₂ (h₃.trans (he.symm.trans_le h₁))
  have hA := mul_right_cancel₀ hpos.ne'
    (le_antisymm h₁ ((h₂.trans h₃).trans_eq he.symm))
  have hd := mul_left_cancel₀ hs.1.ne' (add_left_cancel
    (le_antisymm h₃ (he.symm.trans_le (h₁.trans h₂))))
  refine ⟨hd, orientation P hA,fun c => (per_cycle P hs c).2 ?_⟩
  have hall := hL.symm.trans (hm.trans hR.symm)
  exact mul_left_cancel₀ (P.weight_pos c).ne' ((sum_eq_sum_iff_of_le step).mp hall c (mem_univ _))

/-- The normalized readout bound, without a prior assumption σ > 0. -/
theorem readout (hs : Supports G a t b) (hW : W ≠ 0) (ht : t*|W| = D)
    (htp : 0 < t) (hF : 0 < a.F t) :
    0 < σ ∧ W^2/(D*σ) ≤ 1/(t*a.F t) ∧
      (W^2/(D*σ) = 1/(t*a.F t) → Saturated P a t b) := by
  obtain ⟨hσ,hsat⟩ := aggregate P hs ht (add_pos hF (mul_pos hs.1 htp))
  have hw := abs_pos.mpr hW
  have hd := (mul_pos htp hw).trans_eq ht
  have hp := (mul_pos hw hF).trans_le hσ
  have hid : W^2*(t*a.F t) = D*(|W| * a.F t) := by
    rw [← ht,← sq_abs W]
    ring
  refine ⟨hp, (div_le_div_iff₀ (mul_pos hd hp) (mul_pos htp hF)).mpr ?_, fun e => ?_⟩
  · rw [hid,one_mul]
    exact mul_le_mul_of_nonneg_left hσ hd.le
  · have hh := (div_eq_div_iff (mul_pos hd hp).ne' (mul_pos htp hF).ne').mp e
    rw [hid,one_mul] at hh
    exact hsat (mul_left_cancel₀ hd.ne' hh)

/-- A single branch is selected before the universal quantifier over c
in Saturated. In particular even a tie cannot mix two standard lengths. -/
theorem window_readout {lo x hi : ℝ} (H : Window G j l lo x hi)
    (hW : W ≠ 0) (ht : t*|W| = D) (htp : 0 < t) (hi' : t ∈ Set.Ioo lo hi)
    (hF : ∀ a, Chosen j l a x t → 0 < a.F t) :
    ∃ a b, Chosen j l a x t ∧ Supports G a t b ∧ 0 < σ ∧
      W^2/(D*σ) ≤ 1/(t*a.F t) ∧
      (W^2/(D*σ) = 1/(t*a.F t) → Saturated P a t b) := by
  obtain ⟨a,b,ha,hs⟩ := interval H t hi'
  exact ⟨a,b,ha,hs,readout P hs hW ht htp (hF a ha)⟩

#print axioms readout
#print axioms window_readout
#print axioms absolute_sum
#print axioms orientation
#print axioms per_cycle
#print axioms aggregate
end RingTransfer
