import Swing.Bounded.Optimal

/-! A global test for the ordinary shifted Chebyshev shape. In particular
the drift cap below which this shape is optimal does not depend on the
per-reading tolerance. -/
noncomputable section
open Set Polynomial
open scoped Real
namespace PulseThermal.Swing.Cycle.Bounded

variable {n : ℕ} {z : Point} {d M L j m : ℝ}

theorem sufficient (hn : 3 ≤ n) (ho : Odd n) (hc : Conditions n d M j z m)
    (hj : 0 < j) (he : j = objective n d M L z) : optimal n d M L z := by
  refine ⟨hc.reg.1,?_⟩
  intro y hy
  rw [← he,objective,le_div_iff₀ (sub_pos.mpr (large hn y))]
  have h := obj_eq hn z d M L
  rw [← he] at h
  have h1 := hc.tightF
  have h2 := hc.tightG
  have h3 := mul_nonneg hc.f (sub_nonneg.mpr hy.2.2)
  have h4 := mul_nonneg hc.g (show 0 ≤ 1+y.2 by linarith only [hy.1])
  have h5 := mul_nonneg (sub_nonneg.mpr hc.hi) (sub_nonneg.mpr hy.2.1)
  unfold first at h1 h3
  unfold last at h2 h4
  unfold cost at h ⊢
  linarith only [mul_le_mul_of_nonneg_left (support hn ho hc.reg hy) hj.le,
    h,h1,h2,h3,h4,h5,hc.slack]

theorem optimal_iff (hn : 3 ≤ n) (ho : Odd n) (hz : z ∈ triangle)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) :
    optimal n d M L z ↔ ∃ m, Conditions n d M (objective n d M L z) z m := by
  have h := obj_pos hn hd hM hL hz
  exact ⟨fun hp => conditions hn ho hp rfl h hM,
    fun ⟨_,hc⟩ => sufficient hn ho hc h rfl⟩

def corner : Point := (1,-1)

theorem corner_reg : regular corner := by
  norm_num [regular,triangle,corner]

theorem classic (n : ℕ) : poly n corner = P n := by
  norm_num [poly,span,arg,phase,corner]

theorem classic_height (n : ℕ) : height n corner = gain n := by
  rw [height,classic]
  rfl

theorem classic_site (n i : ℕ) : site n corner i = (Real.cos (angle n i)-1)/2 := by
  norm_num [site,span,arg,phase,corner]

theorem reflection (hn : 3 ≤ n) (ho : Odd n) :
    productAt n corner (-1) = productAt n corner 0 := by
  have h0 : (∏ i ∈ Drift.inner n, -((-1:ℝ)-site n corner i)) = productAt n corner (-1) := by
    rw [Finset.prod_neg,(Drift.card_even ho).neg_one_pow,one_mul,productAt]
  rw [← h0,productAt]
  apply Finset.prod_nbij' (fun i => n-i) (fun i => n-i)
  · intro i hi
    obtain ⟨hu,hv⟩ := Finset.mem_Ioo.mp hi
    exact Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  · intro i hi
    obtain ⟨hu,hv⟩ := Finset.mem_Ioo.mp hi
    exact Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
  · intro i hi
    have h := (Finset.mem_Ioo.mp hi).2
    exact Nat.sub_sub_self h.le
  · intro i hi
    have h := (Finset.mem_Ioo.mp hi).2
    exact Nat.sub_sub_self h.le
  intro i hi
  have h := (Finset.mem_Ioo.mp hi).2
  have eq : angle n (n-i) = π-angle n i := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [angle,angle,Nat.cast_sub h.le]
    field_simp
    ring
  rw [classic_site,classic_site,eq,Real.cos_pi_sub]
  ring

def leverage (n : ℕ) := productAt n corner 1 / productAt n corner 0

theorem ordinary (hn : 3 ≤ n) (ho : Odd n) (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) :
    optimal n d M L corner ↔ M*(gain n-1) ≤ (L+2*M)*leverage n := by
  let q := objective n d M L corner
  have hk : 0 < leverage n := div_pos (top hn _) (zero_pos hn corner_reg)
  have hq : 0 < q := obj_pos hn hd hM hL corner_reg.1
  have h : q*(gain n-1) = L+2*M := by
    have hh := obj_eq hn corner d M L
    rw [classic_height,cost] at hh
    change objective n d M L corner * (gain n-1) = _
    rw [hh]
    norm_num [corner]
    ring
  have hf : first n d M q corner = 2*q*leverage n+2*d-M := by
    rw [first,mult_zero hn,leverage]
    ring
  have hg : last n M q corner = q*leverage n-M := by
    rw [last,mult_last hn,reflection hn ho,leverage]
    ring
  have hg' : 0 ≤ last n M q corner ↔ M*(gain n-1) ≤ (L+2*M)*leverage n := by
    rw [hg,sub_nonneg,← h,mul_right_comm q]
    exact (mul_le_mul_iff_of_pos_right (sub_pos.mpr (gain_gt (by omega : 0<n)))).symm
  constructor
  · intro hz
    exact hg'.mp (ordered hn ho hz rfl hq hM (by norm_num [corner])).g
  intro hu
  have h1 := hg'.mpr hu
  have h2 : 0 ≤ first n d M q corner := by
    rw [hf]
    linarith only [h1,hg,hd,mul_pos hq hk]
  apply sufficient hn ho (j:=q) (m:=M) _ hq rfl
  refine ⟨corner_reg,hM,le_rfl,by ring,h2,h1,?_,?_⟩ <;> simp [corner]

end PulseThermal.Swing.Cycle.Bounded
