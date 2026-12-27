import PulseThermal.Dual

/-! Exact support reduction, including duties between the two uniform bands.
Any maximizing law uses at most two distinct nodes of positive weight.
Any minimizing law has at most one such node strictly between 0 and 1. -/

noncomputable section
open Set
namespace PulseThermal

def Fits (μ : Law) (p m n : ℝ) := μ.mean = m ∧ μ.moment p = n
def Active (μ : Law) (x : ℝ) := ∃ i, 0 < μ.w i ∧ μ.x i = x

def TwoNodes (μ : Law) :=
  ∃ a ∈ UnitSeg, ∃ b ∈ UnitSeg, ∀ x, Active μ x → x = a ∨ x = b

def EndTriple (μ : Law) :=
  ∃ t ∈ OpenUnit, ∀ x, Active μ x → x = 0 ∨ x = t ∨ x = 1

theorem Active.mem {μ : Law} {x : ℝ} (h : Active μ x) : x ∈ UnitSeg := by
  obtain ⟨i, _, rfl⟩ := h
  exact μ.support i

theorem Law.active_eq {μ : Law} {f g : ℝ → ℝ} (h : ∀ x ∈ UnitSeg, f x ≤ g x)
    (ha : μ.avg f = μ.avg g) {x : ℝ} (hx : Active μ x) : f x = g x := by
  obtain ⟨i, hi, rfl⟩ := hx
  refine le_antisymm (h _ (μ.support i)) (le_of_not_gt fun hlt => ?_)
  apply ha.not_lt
  exact Finset.sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_left (h _ (μ.support j)) (μ.positive j))
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hi⟩

theorem two_of_no_three {μ : Law}
    (h : ∀ a b c : ℝ, Active μ a → Active μ b → Active μ c → a < b → b < c → False) :
    TwoNodes μ := by
  by_cases h2 : ∃ a b, Active μ a ∧ Active μ b ∧ a < b
  · obtain ⟨a, b, ha, hb, hab⟩ := h2
    refine ⟨a, ha.mem, b, hb.mem, fun x hx => ?_⟩
    rcases lt_trichotomy x a with hxa | hxa | hxa
    · exact (h x a b hx ha hb hxa hab).elim
    · exact Or.inl hxa
    rcases lt_trichotomy x b with hxb | hxb | hxb
    · exact (h a x b ha hx hb hxa hxb).elim
    · exact Or.inr hxb
    · exact (h a b x ha hb hx hab hxb).elim
  · by_cases h1 : ∃ a, Active μ a
    · obtain ⟨a, ha⟩ := h1
      refine ⟨a, ha.mem, a, ha.mem, fun x hx => Or.inl ?_⟩
      exact le_antisymm (le_of_not_gt fun hlt => h2 ⟨a, x, ha, hx, hlt⟩)
        (le_of_not_gt fun hlt => h2 ⟨x, a, hx, ha, hlt⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, fun x hx => (h1 ⟨x, hx⟩).elim⟩

theorem triple_of_no_two {μ : Law}
    (h : ∀ a b : ℝ, Active μ a → Active μ b → 0 < a → a < b → b < 1 → False) :
    EndTriple μ := by
  have h' : ∃ t ∈ OpenUnit, ∀ x ∈ OpenUnit, Active μ x → x = t := by
    by_cases he : ∃ t ∈ OpenUnit, Active μ t
    · obtain ⟨t, ht, ha⟩ := he
      refine ⟨t, ht, fun x hx hax => ?_⟩
      exact le_antisymm (le_of_not_gt fun hl => h t x ha hax ht.1 hl hx.2)
        (le_of_not_gt fun hl => h x t hax ha hx.1 hl ht.2)
    · exact ⟨1/2, by constructor <;> norm_num, fun x hx ha => (he ⟨x, hx, ha⟩).elim⟩
  obtain ⟨t, ht, he⟩ := h'
  refine ⟨t, ht, fun x hx => ?_⟩
  rcases hx.mem.1.eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  rcases hx.mem.2.eq_or_lt with h1 | h1
  · exact Or.inr (Or.inr h1)
  exact Or.inr (Or.inl (he x ⟨h0, h1⟩ hx))

theorem majorant_two {p d A B C : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (μ : Law) (h : ∀ x ∈ UnitSeg, kernel d x ≤ plane p A B C x)
    (ha : μ.peak d = μ.avg (plane p A B C)) : TwoNodes μ := by
  have hz (x : ℝ) (hx : Active μ x) : residual p d 1 A B C x = 0 := by
    rw [residual, one_mul, Law.active_eq h ha hx, sub_self]
  have h0 (x : ℝ) (hx : x ∈ UnitSeg) : residual p d 1 A B C x ≤ 0 := by
    rw [residual, one_mul]
    exact sub_nonpos.mpr (h _ hx)
  apply two_of_no_three
  intro a b c ha' hb' hc' hab hbc
  obtain ⟨u, hau, hub⟩ := exists_between hab
  obtain ⟨v, hbv, hvc⟩ := exists_between hbc
  have hu := h0 u ⟨ha'.mem.1.trans hau.le, hub.le.trans hb'.mem.2⟩
  have hv := h0 v ⟨hb'.mem.1.trans hbv.le, hvc.le.trans hc'.mem.2⟩
  exact no_alternating_residual hp hd A B C ha'.mem.1 hau hub hbv hvc hc'.mem.2
    (hu.trans (hz a ha').ge) (hu.trans (hz b hb').ge)
    (hv.trans (hz b hb').ge) (hv.trans (hz c hc').ge)

theorem minorant_three {p d A B C : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (μ : Law) (h : ∀ x ∈ UnitSeg, plane p A B C x ≤ kernel d x)
    (ha : μ.avg (plane p A B C) = μ.peak d) : EndTriple μ := by
  have hz (x : ℝ) (hx : Active μ x) : residual p d 1 A B C x = 0 := by
    rw [residual, one_mul, Law.active_eq h ha hx, sub_self]
  have h0 (x : ℝ) (hx : x ∈ UnitSeg) : 0 ≤ residual p d 1 A B C x := by
    rw [residual, one_mul]
    exact sub_nonneg.mpr (h _ hx)
  apply triple_of_no_two
  intro a b ha' hb' ha0 hab hb1
  obtain ⟨t, hat, htb⟩ := exists_between hab
  have ht := h0 t ⟨ha0.le.trans hat.le, htb.le.trans hb1.le⟩
  exact no_alternating_residual hp hd A B C le_rfl ha0 hat htb hb1 le_rfl
    ((hz a ha').le.trans (h0 0 ⟨le_rfl, zero_le_one⟩)) ((hz a ha').le.trans ht)
    ((hz b hb').le.trans ht) ((hz b hb').le.trans (h0 1 ⟨zero_le_one, le_rfl⟩))

theorem upper_attainment {p m n d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (h : Feasible p m n) (hn : n < m ^ p) :
    ∃ μ : Law, Fits μ p m n ∧ TwoNodes μ ∧
      ∀ ν : Law, Fits ν p m n → ν.peak d ≤ μ.peak d := by
  obtain ⟨μ, A, B, C, hm, hp', hplane, heq⟩ :=
    Dual.attained hp h hn (continuous_kernel hd.1)
  have hav : μ.peak d = μ.avg (plane p A B C) := by
    rw [Law.peak, Law.avg_plane, hm, hp', heq]
  refine ⟨μ, ⟨hm, hp'⟩, majorant_two hp hd μ hplane hav, fun ν hv => ?_⟩
  exact (ν.avg_mono hplane).trans_eq (by
    rw [Law.avg_plane, hv.1, hv.2, Law.peak, heq])

theorem lower_attainment {p m n d : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (h : Feasible p m n) (hn : n < m ^ p) :
    ∃ μ : Law, Fits μ p m n ∧ EndTriple μ ∧
      ∀ ν : Law, Fits ν p m n → μ.peak d ≤ ν.peak d := by
  obtain ⟨μ, A, B, C, hm, hp', hplane, heq⟩ :=
    Dual.attained hp h hn (f := fun x => -1 * kernel d x) (continuous_const.mul (continuous_kernel hd.1))
  have hl : ∀ x ∈ UnitSeg, plane p (-A) (-B) (-C) x ≤ kernel d x := by
    intro x hx
    have hu := hplane x hx
    unfold plane at *
    linarith only [hu]
  rw [Law.avg_scale] at heq
  have hav : μ.avg (plane p (-A) (-B) (-C)) = μ.peak d := by
    rw [Law.peak, Law.avg_plane, hm, hp']
    linarith only [heq]
  refine ⟨μ, ⟨hm, hp'⟩, minorant_three hp hd μ hl hav, fun ν hv => ?_⟩
  rw [← hav, Law.avg_plane, hm, hp', ← hv.1, ← hv.2, ← Law.avg_plane]
  exact ν.avg_mono hl

theorem zero_spread {p m n : ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n)
    (hn : n = m ^ p) (μ : Law) (hμ : Fits μ p m n) :
    ∀ x, Active μ x → x = m := by
  let f (x : ℝ) := m ^ p + slopeP p m * (x - m)
  have hg (x : ℝ) (hx : x ∈ UnitSeg) : x ^ p ≤ f x := by
    by_cases he : x = m
    · simp [he, f]
    exact (below_tangent hp h.hm hx he).le
  have heq : μ.avg (fun x => x ^ p) = μ.avg f := by
    change μ.moment p = μ.avg (fun x => m ^ p + slopeP p m * (x - m))
    rw [Law.avg_add, Law.avg_const, Law.avg_scale, Law.avg_sub, Law.avg_const, hμ.2, hn]
    change _ = m ^ p + slopeP p m * (μ.mean - m)
    rw [hμ.1]
    ring
  intro x hx
  by_contra hne
  exact (below_tangent hp h.hm hx.mem hne).ne (Law.active_eq hg heq hx)

theorem Law.avg_single {μ : Law} {m : ℝ} (h : ∀ x, Active μ x → x = m) (f : ℝ → ℝ) :
    μ.avg f = f m := by
  calc
    _ = μ.avg (fun _ => f m) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases (μ.positive i).eq_or_lt with he | he
      · simp [← he]
      · rw [h _ ⟨i, he, rfl⟩]
    _ = _ := μ.avg_const _

/-- Exact reduction for every duty and every feasible measurement from a
physical finite model. The two laws may include compactifying nodes. -/
theorem all_duty {p d m n : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit) (h : Feasible p m n) :
    ∃ lo hi : Law, Fits lo p m n ∧ Fits hi p m n ∧ EndTriple lo ∧ TwoNodes hi ∧
      ∀ μ : Law, Fits μ p m n → lo.peak d ≤ μ.peak d ∧ μ.peak d ≤ hi.peak d := by
  rcases h.upper.eq_or_lt with he | he
  · obtain ⟨a, _, _⟩ := left_exists hp h
    obtain ⟨μ, hm, hn, _⟩ := a.witness ⟨le_rfl, zero_le_one⟩
    have hf : Fits μ p m n := ⟨hm, hn⟩
    have hs := zero_spread hp h he μ hf
    refine ⟨μ, μ, hf, hf, ⟨m, h.hm, fun x hx => Or.inr (Or.inl (hs x hx))⟩,
      ⟨m, Ioo_subset_Icc_self h.hm, m, Ioo_subset_Icc_self h.hm,
        fun x hx => Or.inl (hs x hx)⟩, fun ν hv => ?_⟩
    simp only [Law.peak, Law.avg_single hs, Law.avg_single (zero_spread hp h he ν hv),
      le_refl, and_self]
  obtain ⟨μ, hm, hs, hl⟩ := lower_attainment hp hd h he
  obtain ⟨ν, hn, ht, hu⟩ := upper_attainment hp hd h he
  exact ⟨μ, ν, hm, hn, hs, ht, fun ρ hr => ⟨hl ρ hr, hu ρ hr⟩⟩

end PulseThermal
