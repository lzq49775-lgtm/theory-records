import Swing.DriftCurve

/-! A division-free balance condition. At the two extreme tilts, one
interior interpolation knot hits an endpoint and the condition changes
sign. No floating-point root finder is used for the existence proof. -/
noncomputable section
open Set
open scoped Real
namespace PulseThermal.Swing.Cycle.Drift

def productAt (n : ℕ) (a x : ℝ) := ∏ i ∈ inner n, (x - site n a i)

def equation (n : ℕ) (d w a : ℝ) :=
  productAt n a 1 * (productAt n a 0-2*productAt n a (-1)) *
    (w+2*d*(1-(curve n a).eval 0)) -
  2*d*((curve n a).eval 1-1) * productAt n a 0 * productAt n a (-1)

variable {n : ℕ} {d w a : ℝ}

theorem endpoint_collapse (hn : 3 ≤ n) :
    productAt n 0 (-1) = 0 ∧ productAt n (gap n) 0 = 0 := by
  constructor
  · apply Finset.prod_eq_zero (i:=n-1) (Finset.mem_Ioo.mpr ⟨by omega,by omega⟩)
    rw [sub_eq_zero,site,eq_div_iff (width_pos hn ⟨le_rfl,(gap_pos hn).le⟩).ne',
      (ends hn).2,Real.cos_pi_sub,width,left,sub_zero]
    ring
  · apply Finset.prod_eq_zero (i:=1) (Finset.mem_Ioo.mpr ⟨by omega,by omega⟩)
    rw [site,(ends hn).1,right,sub_self,zero_div,sub_zero]

theorem top_pos (hn : 3 ≤ n) (ha : a ∈ Icc 0 (gap n)) : 0 < productAt n a 1 := by
  apply Finset.prod_pos
  intro i hi
  have hp := width_pos hn ha
  have h : 1/2 ≤ right a := half_cos hn ha
  rw [sub_pos,site,div_lt_iff₀ hp]
  linarith only [Real.cos_le_one (angle n i),h,width_ok hn ha]

theorem zero_pos (hn : 3 ≤ n) (ha : a ∈ Ico 0 (gap n)) : 0 < productAt n a 0 :=
  Finset.prod_pos fun _ hi => sub_pos.mpr (site_neg hn ha hi)

theorem card_even (ho : Odd n) : Even (inner n).card := by
  rw [inner,Nat.card_Ioo]
  obtain ⟨k,h⟩ := ho
  exact ⟨k,by omega⟩

theorem bottom_pos (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioc 0 (gap n)) :
    0 < productAt n a (-1) := by
  have he : 0 < ∏ i ∈ inner n, -((-1:ℝ)-site n a i) :=
    Finset.prod_pos fun _ hi => neg_pos.mpr (sub_neg.mpr (site_lower hn ha hi))
  rw [Finset.prod_neg,(card_even ho).neg_one_pow,one_mul] at he
  exact he

theorem continuous_products (hn : 3 ≤ n) (x : ℝ) :
    ContinuousOn (fun z => productAt n z x) (Icc 0 (gap n)) := by
  apply continuousOn_finset_prod
  intro i _
  apply continuousOn_const.sub
  apply ContinuousOn.div
  · unfold right; fun_prop
  · unfold width right left; fun_prop
  · exact fun _ hz => (width_pos hn hz).ne'

theorem continuous_curve (n : ℕ) (x : ℝ) :
    Continuous (fun a => (curve n a).eval x) := by
  simp only [curve_H,width,right,left]
  apply (H_cont n).comp
  fun_prop

theorem exists_root (hn : 3 ≤ n) (ho : Odd n) (hd : 0 ≤ d) (hw : 0 < w) :
    ∃ a ∈ Ioo 0 (gap n), equation n d w a = 0 := by
  have hc : ContinuousOn (equation n d w) (Icc 0 (gap n)) := by
    have c := continuous_products hn
    have u (x : ℝ) : ContinuousOn (fun a => (curve n a).eval x) (Icc 0 (gap n)) :=
      (continuous_curve n x).continuousOn
    unfold equation
    exact (((c 1).mul ((c 0).sub (continuousOn_const.mul (c (-1))))).mul
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub (u 0))))).sub
      (((continuousOn_const.mul ((u 1).sub continuousOn_const)).mul (c 0)).mul (c (-1)))
  have hv {z} (hz : z ∈ Icc 0 (gap n)) : 0 < w+2*d*(1-(curve n z).eval 0) :=
    add_pos_of_pos_of_nonneg hw (mul_nonneg (by positivity)
      (sub_nonneg.mpr (abs_le.mp (curve_bound hn hz 0 ⟨by norm_num,le_rfl⟩)).2))
  have hs : 0 < equation n d w 0 := by
    have ht : (0:ℝ) ∈ Icc 0 (gap n) := ⟨le_rfl,(gap_pos hn).le⟩
    rw [equation,(endpoint_collapse hn).1,mul_zero,sub_zero,mul_zero,sub_zero]
    exact mul_pos (mul_pos (top_pos hn ht) (zero_pos hn ⟨le_rfl,gap_pos hn⟩)) (hv ht)
  have he : equation n d w (gap n) < 0 := by
    have ht : gap n ∈ Icc 0 (gap n) := ⟨(gap_pos hn).le,le_rfl⟩
    rw [equation,(endpoint_collapse hn).2,zero_sub,mul_zero,zero_mul,sub_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (top_pos hn ht)
      (neg_neg_of_pos (mul_pos (by norm_num) (bottom_pos hn ho ⟨gap_pos hn,le_rfl⟩)))) (hv ht)
  exact intermediate_value_Ioo' (gap_pos hn).le hc ⟨he,hs⟩

end PulseThermal.Swing.Cycle.Drift
