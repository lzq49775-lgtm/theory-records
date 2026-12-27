import PulseThermal.Triple

/-! The two scalar search domains and their unique maximizers. -/

noncomputable section
open Set
namespace PulseThermal

def lowerValue (p d m n t : ℝ) := 1+(d-1)*m-(n-m)*ratio p d t

theorem interval_open {p m n v : ℝ} (hp : p ∈ OpenUnit) (h : Feasible p m n)
    (hv : v ∈ OpenUnit) : Icc v (fastNode p m n) ⊆ OpenUnit :=
  fun _ hx => ⟨hv.1.trans_le hx.1,hx.2.trans_lt (fastNode_spec hp h).1.2⟩

theorem ratio_unique {p d v u a b : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (hv : 0 < v) (hu : u < 1)
    (ha : a ∈ Icc v u) (hb : b ∈ Icc v u)
    (h1 : ∀ x ∈ Icc v u, ratio p d x ≤ ratio p d a)
    (h2 : ∀ x ∈ Icc v u, ratio p d x ≤ ratio p d b) : a = b := by
  have H (a b : ℝ) (ha : a ∈ Icc v u) (hb : b ∈ Icc v u)
      (h1 : ∀ x ∈ Icc v u, ratio p d x ≤ ratio p d a)
      (h2 : ∀ x ∈ Icc v u, ratio p d x ≤ ratio p d b) (hlt : a < b) : False := by
    obtain ⟨c,hac,hcb⟩ := exists_between hlt
    have hc : c ∈ Icc v u := ⟨ha.1.trans hac.le,hcb.le.trans hb.2⟩
    exact not_lt_of_ge (le_min (h1 c hc) (h2 c hc))
      (ratio_no_valley hp hd (hv.trans_le ha.1) hac hcb (hb.2.trans_lt hu))
  exact le_antisymm (le_of_not_gt (H b a hb ha h2 h1)) (le_of_not_gt (H a b ha hb h1 h2))

theorem chord_unique {p d m n v : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (h : Feasible p m n) (hn : n < m^p)
    (hv : v ∈ OpenUnit) (hk : kernel p v = (1-n)/(1-m))
    (a b : Chord p m n)
    (ha : ∀ z : Chord p m n, z.value d ≤ a.value d)
    (hb : ∀ z : Chord p m n, z.value d ≤ b.value d) : a.l = b.l := by
  have H (a b : Chord p m n)
      (ha : ∀ z : Chord p m n, z.value d ≤ a.value d)
      (hb : ∀ z : Chord p m n, z.value d ≤ b.value d) (hab : a.l < b.l) : False := by
    obtain ⟨c,hac,hcb⟩ := exists_between hab
    have hvb := ((Chord.domain hp h hn hv hk b.l).mp ⟨b,rfl⟩).2
    obtain ⟨z,rfl⟩ := (Chord.domain hp h hn hv hk c).mpr
      ⟨a.hl.trans hac.le,hcb.le.trans hvb⟩
    exact not_lt_of_ge (le_min (ha z) (hb z)) (Chord.no_valley hp hd a z b hac hcb)
  exact le_antisymm (le_of_not_gt (H b a hb ha)) (le_of_not_gt (H a b ha hb))

/-- Exact global envelope and the two maximizing objectives. The lower node
ranges in [v,u]. The upper chord is indexed by its left node in [0,v]. -/
theorem two_searches {p d m n v : ℝ} (hp : p ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (h : Feasible p m n) (hn : n < m^p) (hv : v ∈ OpenUnit)
    (hk : kernel p v = (1-n)/(1-m)) :
    ∃ t ∈ Icc v (fastNode p m n), ∃ a : Chord p m n, a.l ∈ Icc 0 v ∧
      (∀ x ∈ Icc v (fastNode p m n), ratio p d x ≤ ratio p d t) ∧
      (∀ b : Chord p m n, b.value d ≤ a.value d) ∧
      (∀ μ : Law, Fits μ p m n → lowerValue p d m n t ≤ μ.peak d ∧ μ.peak d ≤ a.value d) ∧
      ∃ μ ν : Law, Fits μ p m n ∧ Fits ν p m n ∧
        μ.peak d = lowerValue p d m n t ∧ ν.peak d = a.value d := by
  obtain ⟨μ,ν,hμ,hν,⟨t,ht,hs⟩,htwo,hb⟩ := all_duty hp hd h
  have hlo := triple_peak hp hd ht μ hμ hs
  obtain ⟨a,ha⟩ := chord_of_two hν hn htwo
  refine ⟨t,(Triple.domain hp h ht hv hk).mp ⟨μ,hμ,hs⟩,
    a,(Chord.domain hp h hn hv hk a.l).mp ⟨a,rfl⟩,?_,?_,?_,
    ⟨μ,ν,hμ,hν,hlo,(ha d).symm⟩⟩
  · intro x hx
    have hx' := interval_open hp h hv hx
    obtain ⟨η,hη,hxη⟩ := (Triple.domain hp h hx' hv hk).mpr hx
    have hle := (hb η hη).1
    rw [hlo,triple_peak hp hd hx' η hη hxη] at hle
    exact le_of_mul_le_mul_left (by linarith only [hle]) (sub_pos.mpr h.lower)
  · intro b
    obtain ⟨η,hη,he⟩ := b.realize
    rw [ha,← he]
    exact (hb η hη).2
  · intro ρ hρ
    rw [lowerValue,← hlo,ha]
    exact hb ρ hρ

end PulseThermal
