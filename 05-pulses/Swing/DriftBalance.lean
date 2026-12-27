import Swing.DriftSigns
import Swing.DriftRoot

/-! Relate the scalar design equation to the endpoint multipliers, then
choose the exact scale needed by the two indistinguishable experiments. -/
noncomputable section
open Set Polynomial
namespace PulseThermal.Swing.Cycle.Drift

variable {n : ℕ} {a d w : ℝ}

theorem mult_form (n i : ℕ) (a : ℝ) :
    mult n a i = ∏ j ∈ (path n).erase i, (1-knots n a j)/(knots n a i-knots n a j) := by
  simp only [mult,Lagrange.basis,eval_prod,Lagrange.basisDivisor,eval_mul,eval_C,
    eval_sub,eval_X,div_eq_mul_inv]
  exact Finset.prod_congr rfl fun _ _ => mul_comm _ _

theorem mult_zero (hn : 3 ≤ n) (a : ℝ) :
    mult n a 0 = 2 * (productAt n a 1 / productAt n a 0) := by
  have h : 0 < n := by omega
  have hs : (path n).erase 0 = insert n (inner n) := by
    ext i
    simp only [Finset.mem_erase,path,inner,Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
    omega
  rw [mult_form,hs,Finset.prod_insert (by simp [inner]),end_knot h,
    show knots n a 0 = 0 by simp [knots],show ((1:ℝ)- -1)/(0- -1)=2 by norm_num]
  congr 1
  rw [productAt,productAt,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i hi => by rw [at_inner hi]

theorem mult_last (hn : 3 ≤ n) (a : ℝ) :
    mult n a n = -(productAt n a 1 / productAt n a (-1)) := by
  have h : 0 < n := by omega
  have hs : (path n).erase n = insert 0 (inner n) := by
    ext i
    simp only [Finset.mem_erase,path,inner,Finset.mem_range,Finset.mem_insert,Finset.mem_Ioo]
    omega
  rw [mult_form,hs,Finset.prod_insert (by simp [inner]),end_knot h,
    show knots n a 0 = 0 by simp [knots],show ((1:ℝ)-0)/(-1-0)= -1 by norm_num,neg_one_mul]
  congr 1
  rw [productAt,productAt,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i hi => by rw [at_inner hi]

theorem calibration (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioo 0 (gap n))
    (he : equation n d w a = 0) :
    excess n a * (w + 2*d*(1-(curve n a).eval 0)) = 2*d*((curve n a).eval 1-1) := by
  have h1 := zero_pos hn (a:=a) ⟨ha.1.le,ha.2⟩
  have h2 := bottom_pos hn ho (a:=a) ⟨ha.1,ha.2.le⟩
  rw [excess,mult_zero hn,mult_last hn]
  rw [equation] at he
  field_simp
  linarith only [he]

def stretch (p : ℝ[X]) (d w : ℝ) :=
  2*(w+2*d*(1-p.eval 0))/(p.eval 1-1)

theorem stretch_pos {p : ℝ[X]} (hp : Admissible n p) (hd : 0 ≤ d) (hw : 0 < w) :
    0 < stretch p d w := by
  have ht := (abs_le.mp (hp.band 0 ⟨by norm_num,le_rfl⟩)).2
  exact div_pos (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg hw (mul_nonneg (by positivity) (sub_nonneg.mpr ht))))
    (sub_pos.mpr hp.large)

theorem stretch_eq {p : ℝ[X]} (hp : Admissible n p) (d w : ℝ) :
    stretch p d w * (p.eval 1-1) = 2*(w+2*d*(1-p.eval 0)) :=
  div_mul_cancel₀ _ (sub_pos.mpr hp.large).ne'

theorem calibrated (hn : 3 ≤ n) (ho : Odd n) (ha : a ∈ Ioo 0 (gap n))
    (he : equation n d w a = 0) :
    stretch (curve n a) d w * excess n a = 4*d := by
  have h := calibration hn ho ha he
  rw [stretch,div_mul_eq_mul_div,div_eq_iff (sub_pos.mpr (odd_ok hn ho ha).large).ne']
  linarith only [h]

end PulseThermal.Swing.Cycle.Drift
