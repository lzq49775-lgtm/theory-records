import Swing.Bounded.Domain

/-! Interior extrema of the constrained polynomial. Only the two corners
of the triangle can have an extremum merged with an endpoint. -/
noncomputable section
open Set Polynomial Polynomial.Chebyshev
open scoped Real
namespace PulseThermal.Swing.Cycle.Bounded

def site (n : ℕ) (z : Point) (i : ℕ) := (Real.cos (angle n i) - arg n z.1)/span n z
def knots (n : ℕ) (z : Point) (i : ℕ) :=
  if i=0 then 0 else if i=n then -1 else site n z i
def productAt (n : ℕ) (z : Point) (x : ℝ) :=
  ∏ i ∈ Drift.inner n, (x - site n z i)

variable {n i j : ℕ} {z : Point}

theorem contact (hn : 3 ≤ n) (z : Point) (i : ℕ) :
    (poly n z).eval (site n z i) = (-1:ℝ)^i := by
  have he := ripple (by omega : 0 < n) i
  rw [H_eq,node,show 1+2*((Real.cos (angle n i)-1)/2) = Real.cos (angle n i) by ring] at he
  rw [value_T,site,mul_div_cancel₀ _ (span_pos hn z).ne']
  convert he using 2
  ring

theorem site_box (hn : 3 ≤ n) (hz : regular z) (hi : i ∈ Drift.inner n) :
    site n z i ∈ Ioo (-1:ℝ) 0 := by
  have h1 := angle_mem (by omega) (Drift.interior_path hi)
  have h2 := Drift.between hn hi
  have hp := (Drift.gap_pos hn).le
  have hg : Drift.gap n ≤ π := by linarith only [Drift.gap_le hn,Real.pi_pos]
  have hu := Real.strictAntiOn_cos.antitoneOn ⟨hp,hg⟩ h1 h2.1
  have hl := Real.strictAntiOn_cos.antitoneOn h1
    ⟨h1.1.trans h2.2,sub_le_self _ hp⟩ h2.2
  rw [Real.cos_pi_sub] at hl
  constructor
  · rw [site,lt_div_iff₀ (span_pos hn z),span]
    linarith only [hl,coord hn (x:=-z.2) (by linarith only [hz.2.2])]
  · exact div_neg_of_neg_of_pos (sub_neg.mpr (hu.trans_lt (coord hn hz.2.1))) (span_pos hn z)

theorem at_inner (hi : i ∈ Drift.inner n) : knots n z i = site n z i := by
  obtain ⟨h,k⟩ := Finset.mem_Ioo.mp hi
  rw [knots,if_neg h.ne',if_neg k.ne]

theorem end_knot (hn : 0 < n) (z : Point) : knots n z n = -1 := by
  simp [knots,hn.ne']

theorem knot_anti (hn : 3 ≤ n) (hz : regular z) :
    StrictAntiOn (knots n z) (path n : Set ℕ) := by
  intro i hi j hj hij
  have h1 : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases he : i=0
  · subst i
    rw [show knots n z 0 = 0 by simp [knots]]
    rcases h1.eq_or_lt with h|h
    · rw [h,end_knot (by omega : 0 < n)]
      norm_num
    · have hu : j ∈ Drift.inner n := Finset.mem_Ioo.mpr ⟨hij,h⟩
      rw [at_inner hu]
      exact (site_box hn hz hu).2
  have hu : i ∈ Drift.inner n := Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [at_inner hu]
  rcases h1.eq_or_lt with h|h
  · rw [h,end_knot (by omega : 0 < n)]
    exact (site_box hn hz hu).1
  · have hv : j ∈ Drift.inner n := Finset.mem_Ioo.mpr ⟨by omega,h⟩
    rw [at_inner hv]
    have hq := anti (by omega) (Drift.interior_path hu) (Drift.interior_path hv) hij
    unfold node at hq
    exact div_lt_div_of_pos_right (sub_lt_sub_right (by linarith only [hq]) _) (span_pos hn z)

theorem knot_box (hn : 3 ≤ n) (hz : regular z) (hi : i ∈ path n) :
    knots n z i ∈ Icc (-1:ℝ) 0 := by
  by_cases he : i=0
  · norm_num [knots,he]
  by_cases h : i=n
  · rw [h,end_knot (by omega : 0 < n)]
    norm_num
  have ht := Finset.mem_range.mp hi
  have hm : i ∈ Drift.inner n := Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  rw [at_inner hm]
  exact ⟨(site_box hn hz hm).1.le,(site_box hn hz hm).2.le⟩

theorem top (hn : 3 ≤ n) (z : Point) : 0 < productAt n z 1 := by
  apply Finset.prod_pos
  intro i _
  rw [sub_pos,site,div_lt_iff₀ (span_pos hn z)]
  linarith only [Real.cos_le_one (angle n i),arg_low hn z.1,span_low hn z]

theorem zero_pos (hn : 3 ≤ n) (hz : regular z) : 0 < productAt n z 0 :=
  Finset.prod_pos fun _ hi => sub_pos.mpr (site_box hn hz hi).2

theorem bottom (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) : 0 < productAt n z (-1) := by
  have he : 0 < ∏ i ∈ Drift.inner n, -((-1:ℝ)-site n z i) :=
    Finset.prod_pos fun _ hi => neg_pos.mpr (sub_neg.mpr (site_box hn hz hi).1)
  rw [Finset.prod_neg,(Drift.card_even ho).neg_one_pow,one_mul] at he
  exact he

theorem merge_zero (hn : 3 ≤ n) (hz : z.1 = -1) : productAt n z 0 = 0 := by
  apply Finset.prod_eq_zero (i:=1) (Finset.mem_Ioo.mpr ⟨by omega,by omega⟩)
  rw [site,(Drift.ends hn).1,hz,arg,phase,Real.arccos_neg_one,Drift.gap,
    sub_self,zero_div,sub_zero]

theorem merge_last (hn : 3 ≤ n) (hz : z.2 = 1) : productAt n z (-1) = 0 := by
  apply Finset.prod_eq_zero (i:=n-1) (Finset.mem_Ioo.mpr ⟨by omega,by omega⟩)
  rw [sub_eq_zero,site,eq_div_iff (span_pos hn z).ne',(Drift.ends hn).2,Real.cos_pi_sub,
    span,hz,show arg n (-1) = Real.cos (Drift.gap n) by rw [arg,phase,Real.arccos_neg_one,Drift.gap]]
  ring

theorem continuous_product (hn : 3 ≤ n) (x : ℝ) :
    Continuous (fun z => productAt n z x) := by
  apply continuous_finset_prod
  intro i _
  apply continuous_const.sub
  apply Continuous.div
  · unfold arg phase; fun_prop
  · unfold span arg phase; fun_prop
  · exact fun _ => (span_pos hn _).ne'

end PulseThermal.Swing.Cycle.Bounded
