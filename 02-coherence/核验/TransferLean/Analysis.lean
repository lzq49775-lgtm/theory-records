import Transfer
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scalar calculus underlying §3: the cost kernel at positive scale. -/
noncomputable section
namespace RingTransfer.Scalar
open Real Set
set_option maxHeartbeats 1000000

def root (u : ℝ) := √(1+u^2)
def asinh (u : ℝ) := log (u + root u)
def psi (u : ℝ) := asinh u + u*root u
def gap (u : ℝ) := (1+2*u^2)*asinh u - u*root u
def elasticity (u : ℝ) := 2*u*root u/psi u

theorem root_pos (u : ℝ) : 0 < root u :=
  sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))

theorem root_sq (u : ℝ) : root u ^ 2 = 1+u^2 :=
  sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))

theorem asinh_pos {u : ℝ} (hu : 0 < u) : 0 < asinh u := by
  have h : 1 ≤ root u := one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  exact log_pos (by linarith : 1 < u + root u)

theorem psi_pos {u : ℝ} (hu : 0 < u) : 0 < psi u :=
  add_pos (asinh_pos hu) (mul_pos hu (root_pos _))

theorem root_deriv (u : ℝ) : HasDerivAt root (u/root u) u := by
  have h : 0 < 1+u^2 := by positivity
  unfold root
  convert (((hasDerivAt_id' u).pow 2).const_add 1).sqrt h.ne' using 1
  norm_num
  ring

theorem asinh_deriv {u : ℝ} (hu : 0 ≤ u) : HasDerivAt asinh (1/root u) u := by
  have h := root_pos u
  have h1 := add_pos_of_nonneg_of_pos hu h
  unfold asinh
  convert ((hasDerivAt_id' u).add (root_deriv u)).log h1.ne' using 1
  field_simp
  ring

theorem product_deriv (u : ℝ) :
    HasDerivAt (fun x => x*root x) ((1+2*u^2)/root u) u := by
  have h := root_pos u
  convert (hasDerivAt_id' u).mul (root_deriv u) using 1
  field_simp
  linarith only [root_sq u]

theorem psi_deriv {u : ℝ} (hu : 0 ≤ u) : HasDerivAt psi (2*root u) u := by
  have h := root_pos u
  unfold psi
  convert (asinh_deriv hu).add (product_deriv u) using 1
  field_simp
  linarith only [root_sq u]

theorem gap_deriv {u : ℝ} (hu : 0 ≤ u) : HasDerivAt gap (4*u*asinh u) u := by
  unfold gap
  convert (((((hasDerivAt_id' u).pow 2).const_mul 2).const_add 1).mul
    (asinh_deriv hu)).sub (product_deriv u) using 1
  norm_num
  ring

theorem gap_pos {u : ℝ} (hu : 0 < u) : 0 < gap u := by
  have h : StrictMonoOn gap (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
      (fun _ hx => (gap_deriv hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    rw [(gap_deriv hx.le).deriv]
    exact mul_pos (mul_pos (by norm_num) hx) (asinh_pos hx)
  have hz : gap 0 = 0 := by simp [gap,asinh,root]
  exact hz.symm.trans_lt (h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu)

theorem elasticity_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt elasticity ((2 * gap u / root u) / (psi u)^2) u := by
  have hr := root_pos u
  unfold elasticity
  simp_rw [mul_assoc]
  convert ((product_deriv u).const_mul 2).div (psi_deriv hu.le) (psi_pos hu).ne' using 1
  congr 1
  unfold gap psi
  field_simp
  linear_combination 4*u*root u * root_sq u

theorem elasticity_mono : StrictMonoOn elasticity (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun _ hx => (elasticity_deriv hx).continuousAt.continuousWithinAt)
  intro u hu
  have hp : 0 < u := interior_subset hu
  rw [(elasticity_deriv hp).deriv]
  exact div_pos (div_pos (mul_pos (by norm_num) (gap_pos hp)) (root_pos _))
    (sq_pos_of_ne_zero (psi_pos hp).ne')

theorem ratio_deriv {u v q : ℝ} (hu : 0 < u) (hv : 0 < v) (hq : 0 < q) :
    HasDerivAt (fun z => psi (z*u) / psi (z*v))
      ((elasticity (q*u) - elasticity (q*v)) * psi (q*u) / (q*psi (q*v))) q := by
  have huq := mul_pos hq hu
  have hvq := mul_pos hq hv
  have hpu := psi_pos huq
  have hpv := psi_pos hvq
  have du := (psi_deriv huq.le).comp q ((hasDerivAt_id' q).mul_const u)
  have dv := (psi_deriv hvq.le).comp q ((hasDerivAt_id' q).mul_const v)
  convert du.div dv hpv.ne' using 1
  unfold elasticity
  simp only [Function.comp_apply]
  field_simp
  ring

theorem ratio_mono {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    StrictMonoOn (fun q => psi (q*u) / psi (q*v)) (Ioi 0) := by
  have hu := hv.trans hvu
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun _ hx => (ratio_deriv hu hv hx).continuousAt.continuousWithinAt)
  intro q hq
  have hp : 0 < q := interior_subset hq
  rw [(ratio_deriv hu hv hp).deriv]
  have h := elasticity_mono (mul_pos hp hv) (mul_pos hp hu) (mul_lt_mul_of_pos_left hvu hp)
  exact div_pos (mul_pos (sub_pos.mpr h) (psi_pos (mul_pos hp hu)))
    (mul_pos hp (psi_pos (mul_pos hp hv)))

def kernel (A u b : ℝ) := A * psi (√b / 2 * u)

theorem kernel_pos {A u b : ℝ} (hA : 0 < A) (hu : 0 < u) (hb : 0 < b) :
    0 < kernel A u b :=
  mul_pos hA (psi_pos (mul_pos (div_pos (sqrt_pos.mpr hb) (by norm_num)) hu))

theorem kernel_ratio {u v A B : ℝ} (hv : 0 < v) (hvu : v < u)
    (hA : 0 < A) (hB : 0 < B) :
    StrictMonoOn (fun b => kernel A u b / kernel B v b) (Ioi 0) := by
  intro x hx y hy hxy
  have hs : √x / 2 < √y / 2 :=
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (le_of_lt hx) hxy) (by norm_num)
  have h := ratio_mono hv hvu (div_pos (sqrt_pos.mpr hx) (by norm_num))
    (div_pos (sqrt_pos.mpr hy) (by norm_num)) hs
  dsimp only [kernel]
  rw [mul_div_mul_comm,mul_div_mul_comm A _ B _]
  exact mul_lt_mul_of_pos_left h (div_pos hA hB)

/-- The only geometric inputs here are positivity and the kernel
representations in (4), plus the definition of a standard cycle. -/
theorem comparison {ι : Type*} {G : Geometry ι} {j : Arm ι}
    (regular : ∀ c, 0 < G.area c → j.standard c → ∀ b, 0 < b → G.cost c b = j.H b)
    (ref : 0 < j.len ∧ ∃ B > 0, ∀ b > 0, j.H b = kernel B j.len b)
    (geom : ∀ c, 0 < G.area c → 0 < G.eff c ∧
      ∃ A > 0, ∀ b > 0, G.cost c b = kernel A (G.eff c) b) :
    Comparison G j := by
  obtain ⟨hv,B,hB,hj⟩ := ref
  refine ⟨regular,?_,?_⟩
  · intro c hc hlt x hx y hy hxy
    obtain ⟨hu,A,hA,he⟩ := geom c hc
    have h := (kernel_ratio hu hlt hB hA).monotoneOn hx hy hxy
    simp only [he _ hx,he _ hy,hj _ hx,hj _ hy]
    apply (div_le_div_iff₀ (kernel_pos hB hv hy) (kernel_pos hB hv hx)).mpr
    rw [mul_comm,mul_comm (kernel A _ x)]
    exact (div_le_div_iff₀ (kernel_pos hA hu hx) (kernel_pos hA hu hy)).mp h
  · intro c hc hlt x hx y hy hxy
    obtain ⟨_,A,hA,he⟩ := geom c hc
    simp only [he _ hx,he _ hy,hj _ hx,hj _ hy]
    exact (kernel_ratio hv hlt hA hB).monotoneOn hx hy hxy

#print axioms elasticity_mono
#print axioms kernel_ratio
#print axioms comparison
end RingTransfer.Scalar
