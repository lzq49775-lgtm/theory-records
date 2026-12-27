import PulseThermal.Balance
import PulseThermal.Design

/-! Transport of the five alternating contacts to a competing exponent.
One of the two outer contacts improves strictly whenever the competing
fraction differs. Only the interior law needs to be physical at this step. -/

noncomputable section
open Set
namespace PulseThermal.Timing
open Sampling

variable {d p q c E l t r : ℝ}

def rule (d c E m n : ℝ) := 1 + E + (d-1+c)*m - c*n

theorem balanced_uniform (h : Balanced d p c E) (μ : Law) :
    |μ.peak d - rule d c E μ.mean (μ.moment p)| ≤ E := by
  have hlo := μ.avg_mono (f := fun _ => 0) (g := gap d p c) (fun x hx => (h.band x hx).1)
  have hhi := μ.avg_mono (f := gap d p c) (g := fun _ => 2*E) (fun x hx => (h.band x hx).2)
  have he : μ.avg (gap d p c) = μ.peak d - rule d c E μ.mean (μ.moment p) + E := by
    unfold gap
    rw [Law.avg_sub,Law.avg_scale,Law.avg_sub,Law.avg_sub,Law.avg_add,
      Law.avg_const,Law.avg_scale]
    change c * (μ.moment p - μ.mean) - (1 + (d-1)*μ.mean - μ.peak d) = _
    unfold rule
    ring
  rw [Law.avg_const,he] at hlo hhi
  exact abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩

/-- A pair of indistinguishable laws with a specified separation. -/
def Obstruction (d q E : ℝ) (s : Prop) : Prop :=
  ∃ μ ν : Law, ν.Physical ∧ Fits μ q ν.mean (ν.moment q) ∧
    2*E ≤ ν.peak d - μ.peak d ∧ (s → 2*E < ν.peak d - μ.peak d)

theorem pair_obstruction {a b u v A B C : ℝ} {s : Prop}
    (ha : a ∈ UnitSeg) (hb : b ∈ UnitSeg) (hl : l ∈ OpenUnit) (hr : r ∈ OpenUnit)
    (hu : u ∈ OpenUnit) (hv : v ∈ OpenUnit)
    (h1 : blend u a b = blend v l r) (h2 : blend u (a^q) (b^q) = blend v (l^q) (r^q))
    (ha' : residual q d 1 A B C a ≤ -E) (hb' : residual q d 1 A B C b ≤ -E)
    (hs : s → residual q d 1 A B C a < -E ∨ residual q d 1 A B C b < -E)
    (hl' : residual q d 1 A B C l = E) (hr' : residual q d 1 A B C r = E) :
    Obstruction d q E s := by
  let μ := Law.pair ha hb (Ioo_subset_Icc_self hu)
  let ν := Law.pair (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hv)
  have hm : μ.mean = ν.mean := by
    rw [Law.mean,Law.mean,Law.pair_avg,Law.pair_avg]
    exact h1
  have hn : μ.moment q = ν.moment q := by
    rw [Law.moment,Law.moment,Law.pair_avg,Law.pair_avg]
    exact h2
  let f := residual q d 1 A B C
  have eq (ρ : Law) : ρ.avg f = ρ.peak d - (A + B*ρ.mean + C*ρ.moment q) := by
    unfold f residual
    rw [Law.avg_sub,Law.avg_scale,one_mul,Law.avg_plane,Law.peak]
  have hν : ν.avg f = E := by
    rw [Law.pair_avg]
    unfold f
    rw [hl',hr']
    exact blend_self v E
  have leA := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu.2.le)
  have leB := mul_le_mul_of_nonneg_left hb' hu.1.le
  have hμ : μ.avg f ≤ -E := by
    rw [Law.pair_avg]
    exact (add_le_add leA leB).trans_eq (blend_self u (-E))
  have hμ' (h : s) : μ.avg f < -E := by
    rw [Law.pair_avg]
    rcases hs h with hlt|hlt
    · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt (sub_pos.mpr hu.2)) leB).trans_eq
        (blend_self u (-E))
    · exact (add_lt_add_of_le_of_lt leA (mul_lt_mul_of_pos_left hlt hu.1)).trans_eq (blend_self u (-E))
  rw [eq] at hν
  rw [eq,hm,hn] at hμ
  refine ⟨μ,ν,inside_pair hl hr hv,⟨hm,hn⟩,by linarith only [hν,hμ],?_⟩
  intro h
  have ht := hμ' h
  rw [eq,hm,hn] at ht
  linarith only [ht,hν]

theorem projection (hp : p ∈ OpenUnit) (hq : q ∈ OpenUnit) (hd : d ∈ OpenUnit)
    (hc : 0 < c) (hl : 0 < l) (hlt : l < t) (htr : t < r) (hr : r < 1)
    (hl' : gap d p c l = 2*E) (ht' : gap d p c t = 0) (hr' : gap d p c r = 2*E) :
    ∃ A B C, residual q d 1 A B C l = E ∧ residual q d 1 A B C t = -E ∧
      residual q d 1 A B C r = E ∧
      ((residual q d 1 A B C 0 ≤ -E ∧ (q ≠ p → residual q d 1 A B C 0 < -E)) ∨
       (residual q d 1 A B C 1 ≤ -E ∧ (q ≠ p → residual q d 1 A B C 1 < -E))) := by
  have h : ∃ a b g, plane q a b g l = l^p ∧ plane q a b g t = t^p ∧ plane q a b g r = r^p ∧
      ((plane q a b g 0 ≤ (0:ℝ)^p ∧ (q ≠ p → plane q a b g 0 < (0:ℝ)^p)) ∨
       (plane q a b g 1 ≤ (1:ℝ)^p ∧ (q ≠ p → plane q a b g 1 < (1:ℝ)^p))) := by
    by_cases he : p = q
    · subst q
      exact ⟨0,0,1,by simp [plane]⟩
    obtain ⟨a,b,g,h1,h2,h3,h4⟩ := power_interpolation_strict hp hq he le_rfl hl hlt htr hr le_rfl
    exact ⟨a,b,g,h1,h2,h3,h4.imp (fun z => ⟨z.le,fun _ => z⟩) (fun z => ⟨z.le,fun _ => z⟩)⟩
  obtain ⟨a,b,g,h1,h2,h3,h4⟩ := h
  let A := 1 + E - c*a
  let B := d - 1 + c - c*b
  let C := -c*g
  have eq (x : ℝ) : residual q d 1 A B C x =
      gap d p c x - E + c * (plane q a b g x - x^p) := by
    unfold residual gap A B C plane
    ring
  have outer (x : ℝ) (hx : gap d p c x = 0)
      (h5 : plane q a b g x ≤ x^p ∧ (q ≠ p → plane q a b g x < x^p)) :
      residual q d 1 A B C x ≤ -E ∧ (q ≠ p → residual q d 1 A B C x < -E) := by
    rw [eq,hx,zero_sub]
    exact ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h5.1)),
      fun hne => add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hc (sub_neg.mpr (h5.2 hne)))⟩
  refine ⟨A,B,C,?_,?_,?_,?_⟩
  · rw [eq,h1,hl']; ring
  · rw [eq,h2,ht']; ring
  · rw [eq,h3,hr']; ring
  · exact h4.imp (outer 0 (by simp [gap,kernel_zero hd.1,Real.zero_rpow hp.1.ne']))
      (outer 1 (by simp [gap]))

theorem obstruction (hd : d ∈ OpenUnit) (h : Balanced d p c E) (hq : q ∈ OpenUnit) :
    Obstruction d q E (q ≠ p) := by
  obtain ⟨l,t,r,hl,hlt,htr,hr,hl',ht',hr'⟩ := h.contacts
  have hl0 : l ∈ OpenUnit := ⟨hl,hlt.trans (htr.trans hr)⟩
  have ht0 : t ∈ UnitSeg := ⟨(hl.trans hlt).le,(htr.trans hr).le⟩
  have hr0 : r ∈ OpenUnit := ⟨hl.trans (hlt.trans htr),hr⟩
  obtain ⟨A,B,C,h1,h2,h3,h4⟩ :=
    projection (p := p) ⟨h.time.1,h.time.2.trans hd.2⟩ hq hd h.coeff.1 hl hlt htr hr hl' ht' hr'
  rcases h4 with left|right
  · obtain ⟨u,hu,v,hv,hm,hn⟩ := intersect hq le_rfl hl hlt htr hr.le
    exact pair_obstruction ⟨le_rfl,zero_le_one⟩ ht0 hl0 hr0 hu hv hm hn left.1 h2.le
      (fun hne => Or.inl (left.2 hne)) h1 h3
  · obtain ⟨v,hv,u,hu,hm,hn⟩ := intersect hq hl.le hlt htr hr le_rfl
    exact pair_obstruction ht0 ⟨zero_le_one,le_rfl⟩ hl0 hr0 hu hv hm.symm hn.symm h2.le right.1
      (fun hne => Or.inr (right.2 hne)) h1 h3

end PulseThermal.Timing
