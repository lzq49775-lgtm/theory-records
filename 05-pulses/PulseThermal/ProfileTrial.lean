import PulseThermal.NoisyRisk
import PulseThermal.ProfileOrder

/-! A finite lower certificate for minimax recovery with readout tolerances.
These tests require no bound on the number of modes of a competing model. -/
noncomputable section
open Set
namespace PulseThermal.Robust.Sites

variable {s : Sites} {a b e d q p u v k : ℝ}

def D (s : Sites) (d e a b : ℝ) :=
  blend a (kernel d s.l) (kernel d s.r) - blend b (kernel d e) (kernel d s.t)

structure Front (s : Sites) (d v k e a b : ℝ) : Prop where
  aw : a ∈ OpenUnit
  bw : b ∈ OpenUnit
  terminal : |s.F e a b 1| ≤ 2*v
  gap : 2*k ≤ s.D d e a b

theorem Front.trial (h : s.Front d v k e a b) (he : e = 0 ∨ e = 1)
    (hq : q ∈ OpenUnit) : Trial d q v k (s.F e a b q) := by
  have he' : e ∈ UnitSeg := by rcases he with rfl|rfl <;> simp [UnitSeg]
  have hp : e^q = e := by
    rcases he with rfl|rfl
    · exact Real.zero_rpow hq.1.ne'
    · exact Real.one_rpow _
  let μ := Law.pair (Ioo_subset_Icc_self s.left) (Ioo_subset_Icc_self s.right)
    (Ioo_subset_Icc_self h.aw)
  let ν := Law.pair he' (Ioo_subset_Icc_self s.mid) (Ioo_subset_Icc_self h.bw)
  have hf : Feasible q ν.mean (ν.moment q) := by
    rw [Law.mean,Law.moment,Law.pair_avg,Law.pair_avg]
    change Feasible q (blend b e s.t) (blend b (e^q) (s.t^q))
    refine ⟨blend_inside he' s.mid h.bw,?_,?_⟩
    · rw [hp]
      exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
        (Real.self_lt_rpow_of_lt_one s.mid.1 s.mid.2 hq.2) h.bw.1)
    · exact (power_concave hq).2 he' (Ioo_subset_Icc_self s.mid)
        (sub_nonneg.mpr h.bw.2.le) h.bw.1.le (sub_add_cancel 1 b)
  refine ⟨μ,ν,Law.feasible hq (Sampling.inside_pair s.left s.right h.aw),hf,?_,?_,?_⟩
  · rw [Law.mean,Law.mean,Law.pair_avg,Law.pair_avg]
    have ht := h.terminal
    simp only [F,Real.rpow_one] at ht
    exact ht
  · rw [Law.moment,Law.moment,Law.pair_avg,Law.pair_avg,hp]
    rfl
  · rw [Law.peak,Law.peak,Law.pair_avg,Law.pair_avg]
    exact h.gap

/-- The first two trials supply the lower moment inequalities on either
side of p. The third trial supplies an upper inequality to its right. -/
structure Tests (s : Sites) (d p u v k a b i j m n : ℝ) : Prop where
  frontA : s.Front d v k 0 a b
  frontB : s.Front d v k 1 i j
  frontC : s.Front d v k 0 m n
  minA : -2*u ≤ s.F 0 a b p
  minB : -2*u ≤ s.F 1 i j p
  maxA : s.F 0 a b p ≤ 0
  maxB : s.F 1 i j p ≤ 0
  ordA : s.F 0 a b p ≤ s.F 0 a b 1
  ordB : s.F 1 i j p ≤ s.F 1 i j 1
  maxC : s.F 0 m n p ≤ 0
  oneC : s.F 0 m n 1 ≤ 0
  negA : s.G a b p < 0
  posB : 0 < s.G i j p

variable {i j m n : ℝ}

theorem Tests.lower (h : s.Tests d p u v k a b i j m n)
    (hd : d ∈ OpenUnit) (hp : p ∈ OpenUnit) (hu : 0 ≤ u) (hq : q ∈ OpenUnit) :
    k ≤ risk d q u v := by
  have A := h.frontA.trial (Or.inl rfl) hq
  have B := h.frontB.trial (Or.inr rfl) hq
  have C := h.frontC.trial (Or.inl rfl) hq
  rcases lt_trichotomy q p with hl|he|hr
  · exact sandwich hd hq hu A B
      (h.minA.trans (left_above h.frontA.aw hp.2 h.negA h.ordA hl).le)
      ((left_below h.frontB.aw h.posB h.maxB hq.1 hl).le.trans (by linarith only [hu]))
  · subst q
    exact A.lower hd hp (abs_le.mpr ⟨by linarith only [h.minA],
      h.maxA.trans (by linarith only [hu])⟩)
  · exact sandwich hd hq hu B C
      (h.minB.trans (right_above h.frontB.aw h.posB h.ordB hr hq.2).le)
      ((right_below h.frontC.aw h.maxC h.oneC hr hq.2).le.trans (by linarith only [hu]))

end PulseThermal.Robust.Sites
