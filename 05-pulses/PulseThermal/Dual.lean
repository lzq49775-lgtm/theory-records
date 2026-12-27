import PulseThermal.Feasible
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.Compact

/-! A constructive finite-dimensional reduction for the two-moment problem.
First mix two points to fix the mean, then mix two mean-preserving pairs.
A scalar supporting-line lemma applied twice gives a global majorant. -/

noncomputable section
open Set
namespace PulseThermal

def blend (w a b : ℝ) := (1 - w) * a + w * b

theorem blend_self (w a : ℝ) : blend w a a = a := by unfold blend; ring

def Law.mix (μ ν : Law) {w : ℝ} (hw : w ∈ UnitSeg) : Law where
  n := μ.n + ν.n
  x := Fin.append μ.x ν.x
  w := Fin.append (fun i => (1 - w) * μ.w i) (fun i => w * ν.w i)
  support i := by
    induction i using Fin.addCases with
    | left i => simpa using μ.support i
    | right i => simpa using ν.support i
  positive i := by
    induction i using Fin.addCases with
    | left i => simpa using mul_nonneg (sub_nonneg.mpr hw.2) (μ.positive i)
    | right i => simpa using mul_nonneg hw.1 (ν.positive i)
  mass := by
    rw [Fin.sum_univ_add]
    simp [← Finset.mul_sum, μ.mass, ν.mass]

theorem Law.mix_avg (μ ν : Law) {w : ℝ} (hw : w ∈ UnitSeg) (f : ℝ → ℝ) :
    (μ.mix ν hw).avg f = blend w (μ.avg f) (ν.avg f) := by
  unfold avg mix
  dsimp only
  rw [Fin.sum_univ_add]
  simp [blend, mul_assoc, Finset.mul_sum]

theorem Law.mix_physical {μ ν : Law} (hm : μ.Physical) (hn : ν.Physical)
    {w : ℝ} (hw : w ∈ UnitSeg) : (μ.mix ν hw).Physical := by
  intro i
  change Fin.append μ.x ν.x i ∈ OpenUnit
  induction i using Fin.addCases with
  | left i => simpa using hm i
  | right i => simpa using hn i

/-- A supporting line exists at an interior abscissa if all chords there
lie below the prescribed value. No topological structure on the index set. -/
theorem support_line {ι : Type} (S : Set ι) (X Y : ι → ℝ) (m z : ℝ)
    (hl : ∃ i ∈ S, X i < m) (hr : ∃ j ∈ S, m < X j)
    (hb : ∀ i ∈ S, ∀ j ∈ S, ∀ w ∈ UnitSeg, blend w (X i) (X j) = m →
      blend w (Y i) (Y j) ≤ z) :
    ∃ b : ℝ, ∀ i ∈ S, Y i ≤ z + b * (X i - m) := by
  let U : Set ℝ := {q | ∃ j ∈ S, m < X j ∧ q = (Y j - z) / (X j - m)}
  have ub (i : ι) (hi : i ∈ S) (hi' : X i < m) : (Y i - z) / (X i - m) ∈ upperBounds U := by
    rintro q ⟨j, hj, hj', rfl⟩
    have hpos := sub_pos.mpr (hi'.trans hj')
    let w := (m - X i) / (X j - X i)
    have hw : w ∈ UnitSeg := ⟨(div_pos (sub_pos.mpr hi') hpos).le,
      (div_le_one hpos).mpr (sub_le_sub_right hj'.le _)⟩
    have hmean : blend w (X i) (X j) = m := by
      unfold blend w
      field_simp
      ring
    have h := hb i hi j hj w hw hmean
    unfold blend w at h
    rw [div_le_iff₀ (sub_pos.mpr hj'), div_mul_eq_mul_div, le_div_iff_of_neg (sub_neg.mpr hi')]
    field_simp at h
    linarith only [(div_le_iff₀ hpos).mp h]
  obtain ⟨l, hl, hl'⟩ := hl
  obtain ⟨r, hr, hr'⟩ := hr
  have hu : U.Nonempty := ⟨_, r, hr, hr', rfl⟩
  have hbu : BddAbove U := ⟨_, ub l hl hl'⟩
  refine ⟨sSup U, ?_⟩
  intro i hi
  rcases lt_trichotomy (X i) m with h | h | h
  · have hz := (le_div_iff_of_neg (sub_neg.mpr h)).mp (csSup_le hu (ub i hi h))
    linarith only [hz]
  · have h0 := hb i hi i hi 0 ⟨le_rfl, zero_le_one⟩ ((blend_self _ _).trans h)
    rw [blend_self] at h0
    simpa only [h, sub_self, mul_zero, add_zero] using h0
  · have hz : (Y i - z) / (X i - m) ≤ sSup U := le_csSup hbu ⟨i, hi, h, rfl⟩
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hz]

namespace Dual

abbrev I := ↥UnitSeg
abbrev Two := I × I × I
abbrev Four := Two × Two × I

def eval2 (f : ℝ → ℝ) (u : Two) := blend u.2.2 (f u.1) (f u.2.1)
def eval4 (f : ℝ → ℝ) (v : Four) := blend v.2.2 (eval2 f v.1) (eval2 f v.2.1)
def pairs (m : ℝ) := {u : Two | eval2 id u = m}
def domain (p m n : ℝ) := {v : Four | v.1 ∈ pairs m ∧ v.2.1 ∈ pairs m ∧
  eval4 (fun x => x ^ p) v = n}

def twoLaw (u : Two) := Law.pair u.1.property u.2.1.property u.2.2.property
def fourLaw (v : Four) := (twoLaw v.1).mix (twoLaw v.2.1) v.2.2.property

theorem avg_four (v : Four) (f : ℝ → ℝ) : (fourLaw v).avg f = eval4 f v := by
  unfold fourLaw twoLaw
  rw [Law.mix_avg, Law.pair_avg, Law.pair_avg]
  rfl

theorem cont2 {f : ℝ → ℝ} (hf : Continuous f) : Continuous (eval2 f) := by
  unfold eval2 blend
  exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
    (hf.comp (continuous_subtype_val.comp continuous_fst))).add
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
        (hf.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))

theorem cont4 {f : ℝ → ℝ} (hf : Continuous f) : Continuous (eval4 f) := by
  unfold eval4 blend
  exact ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).mul
    ((cont2 hf).comp continuous_fst)).add
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
        ((cont2 hf).comp (continuous_fst.comp continuous_snd)))

theorem compact_domain {p : ℝ} (hp : p ∈ OpenUnit) (m n : ℝ) : IsCompact (domain p m n) := by
  have h : IsClosed (pairs m) := isClosed_eq (cont2 continuous_id) continuous_const
  have hc : IsClosed (domain p m n) := (h.preimage continuous_fst).inter
    ((h.preimage (continuous_fst.comp continuous_snd)).inter
      (isClosed_eq (cont4 (Real.continuous_rpow_const hp.1.le)) continuous_const))
  exact hc.isCompact

theorem domain_nonempty {p m n : ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n) :
    (domain p m n).Nonempty := by
  obtain ⟨a, _, _⟩ := left_exists hp h
  let u : Two := (⟨0, le_rfl, zero_le_one⟩, ⟨a.t, Ioo_subset_Icc_self a.ht⟩, ⟨a.w, a.hw⟩)
  have hu : u ∈ pairs m := a.first
  refine ⟨(u, u, ⟨0, le_rfl, zero_le_one⟩), hu, hu, ?_⟩
  exact (blend_self _ _).trans a.second

theorem on_chords {p m n z : ℝ} {f : ℝ → ℝ} (hp : p ∈ OpenUnit)
    (h : Feasible p m n) (hn : n < m ^ p)
    (hb : ∀ v ∈ domain p m n, eval4 f v ≤ z) :
    ∃ C : ℝ, ∀ u ∈ pairs m, eval2 f u ≤ z + C * (eval2 (fun x => x ^ p) u - n) := by
  let O : I := ⟨0, le_rfl, zero_le_one⟩
  let E : I := ⟨1, zero_le_one, le_rfl⟩
  let M : I := ⟨m, Ioo_subset_Icc_self h.hm⟩
  apply support_line (pairs m) (eval2 (fun x => x ^ p)) (eval2 f) n z
  · refine ⟨(O, E, M), ?_, ?_⟩
    · change blend m 0 1 = m
      simp [blend]
    · change blend m (0 ^ p) (1 ^ p) < n
      simpa [blend, Real.zero_rpow hp.1.ne'] using h.lower
  · refine ⟨(M, M, O), blend_self _ _, ?_⟩
    change n < blend 0 (m ^ p) (m ^ p)
    rwa [blend_self]
  · intro i hi j hj w hw he
    exact hb (i, j, ⟨w, hw⟩) ⟨hi, hj, he⟩

theorem pointwise {p m n z C : ℝ} {f : ℝ → ℝ} (hm : m ∈ OpenUnit)
    (hC : ∀ u ∈ pairs m, eval2 f u ≤ z + C * (eval2 (fun x => x ^ p) u - n)) :
    ∃ B : ℝ, ∀ x ∈ UnitSeg, f x ≤ plane p (z - B * m - C * n) B C x := by
  have hs : ∃ B : ℝ, ∀ x ∈ UnitSeg, f x - C * x ^ p ≤ (z - C * n) + B * (x - m) := by
    apply support_line UnitSeg id (fun x => f x - C * x ^ p) m (z - C * n)
      ⟨0, ⟨le_rfl, zero_le_one⟩, hm.1⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, hm.2⟩
    intro a ha b hb w hw he
    have hh := hC (⟨a, ha⟩, ⟨b, hb⟩, ⟨w, hw⟩) he
    change blend w (f a) (f b) ≤ z + C * (blend w (a ^ p) (b ^ p) - n) at hh
    unfold blend at *
    linarith only [hh]
  obtain ⟨B, hB⟩ := hs
  refine ⟨B, fun x hx => ?_⟩
  unfold plane
  linarith only [hB x hx]

/-- Existence, attainment, and a supporting plane at once. -/
theorem attained {p m n : ℝ} {f : ℝ → ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n)
    (hn : n < m ^ p) (hf : Continuous f) :
    ∃ (μ : Law) (A B C : ℝ), μ.mean = m ∧ μ.moment p = n ∧
      (∀ x ∈ UnitSeg, f x ≤ plane p A B C x) ∧ μ.avg f = A + B * m + C * n := by
  obtain ⟨v, hv, hmax⟩ := (compact_domain hp m n).exists_isMaxOn (domain_nonempty hp h)
    (cont4 hf).continuousOn
  obtain ⟨C, hC⟩ := on_chords hp h hn (f := f) (z := eval4 f v) (fun _ hw => hmax hw)
  obtain ⟨B, hB⟩ := pointwise h.hm hC
  refine ⟨fourLaw v, eval4 f v - B * m - C * n, B, C, ?_, ?_, hB, ?_⟩
  · rw [Law.mean, avg_four, eval4, show eval2 id v.1 = m from hv.1,
      show eval2 id v.2.1 = m from hv.2.1, blend_self]
  · rw [Law.moment, avg_four]
    exact hv.2.2
  · rw [avg_four]
    ring

end Dual
end PulseThermal
