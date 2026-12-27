import Stationary
import Mathlib.Data.Complex.BigOperators

/-! A real finite-state jump rate matrix acts on complex observables by its
backward generator. The measure need not be normalized. -/
noncomputable section
namespace Five.Bridge
open Finset
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι]
def flow (μ : ι → ℝ) (k : ι → ι → ℝ) (i j : ι) := μ i * k i j

def generator (k : ι → ι → ℝ) (z : ι → ℂ) (i : ι) : ℂ :=
  ∑ j, (k i j : ℂ) * (z j - z i)

def mode (k : ι → ι → ℝ) (z : ι → ℂ) (r ω : ℝ) :=
  ∀ i, generator k z i = (-(r : ℂ) + (ω : ℂ)*Complex.I) * z i

def xy (z : ι → ℂ) (i : ι) : Pt := ((z i).re,(z i).im)
def V (μ : ι → ℝ) (z : ι → ℂ) := ∑ i, μ i * norm2 (xy z i)

variable {μ : ι → ℝ} {k : ι → ι → ℝ} {z : ι → ℂ} {r ω p : ℝ}

private lemma parts (hm : mode k z r ω) (i : ι) :
    (∑ j, k i j * ((z j).re - (z i).re)) = -r*(z i).re - ω*(z i).im ∧
    (∑ j, k i j * ((z j).im - (z i).im)) = -r*(z i).im + ω*(z i).re := by
  have hr := congrArg Complex.re (hm i)
  have hi := congrArg Complex.im (hm i)
  simp [generator,Complex.mul_re,Complex.mul_im] at hr hi
  constructor <;> linarith only [hr,hi]

theorem spectral (hb : balanced (flow μ k)) (hm : mode k z r ω) :
    W (flow μ k) (xy z) = ω * V μ z ∧ D (flow μ k) (xy z) = r * V μ z := by
  have hw (i : ι) : (∑ j, flow μ k i j * wedge (xy z i) (xy z j)) =
      ω * (μ i * norm2 (xy z i)) := by
    obtain ⟨hx,hy⟩ := parts hm i
    calc
      _ = μ i * ((z i).re * (∑ j, k i j * ((z j).im - (z i).im)) -
                 (z i).im * (∑ j, k i j * ((z j).re - (z i).re))) := by
        simp only [mul_sum,← sum_sub_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        simp only [flow,wedge,xy]
        ring
      _ = _ := by rw [hx,hy]; simp only [norm2,xy]; ring
  have hd (i : ι) : (∑ j, flow μ k i j * norm2 (xy z j - xy z i)) =
      (∑ j, flow μ k i j * (norm2 (xy z j) - norm2 (xy z i))) +
        (2*r) * (μ i * norm2 (xy z i)) := by
    obtain ⟨hx,hy⟩ := parts hm i
    calc
      _ = (∑ j, flow μ k i j * (norm2 (xy z j) - norm2 (xy z i))) -
         (2*μ i) * ((z i).re * (∑ j, k i j * ((z j).re - (z i).re)) +
                     (z i).im * (∑ j, k i j * ((z j).im - (z i).im))) := by
        simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
        refine sum_congr rfl (fun j _ => ?_)
        simp only [flow,norm2,xy,Prod.fst_sub,Prod.snd_sub]
        ring
      _ = _ := by rw [hx,hy]; simp only [norm2,xy]; ring
  constructor
  · simp only [W,hw,V,mul_sum]
  · unfold D
    simp only [hd,sum_add_distrib]
    rw [cancel hb (fun i => norm2 (xy z i)),zero_add,← mul_sum]
    unfold V
    ring

lemma V_pos (hμ : ∀ i, 0 < μ i) (hz : z ≠ 0) : 0 < V μ z := by
  have hn : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i,hi⟩ := hn
  have hp : 0 < norm2 (xy z i) := by
    by_contra! h
    simp only [norm2,xy] at h
    apply hi
    apply Complex.ext
    · simp only [Complex.zero_re]
      nlinarith [sq_nonneg (z i).im]
    · simp only [Complex.zero_im]
      nlinarith [sq_nonneg (z i).re]
  exact sum_pos' (fun j _ => mul_nonneg (hμ j).le (norm2_nn _))
    ⟨i,mem_univ _,mul_pos (hμ i) hp⟩

/-- A non-real eigenmode forces decay and nonzero net current. The estimate
for the pseudo-entropy rate permits one-directional jumps. -/
theorem pseudo_mode (hk : ∀ i j, 0 ≤ k i j)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) (hω : ω ≠ 0) :
    0 < r ∧ p*ω^2 ≤ k0*r*sigmaPS (flow μ k) := by
  have hμ (i : ι) := hp.trans_le (hl i)
  have hf (i j : ι) : 0 ≤ flow μ k i j := mul_nonneg (hμ i).le (hk i j)
  have hv := V_pos hμ hz
  obtain ⟨hw,hd⟩ := spectral hb hm
  have hu := current_bound hf hb (xy z)
  have hj := current_exists hb (show W (flow μ k) (xy z) ≠ 0 by
    rw [hw]; exact mul_ne_zero hω hv.ne')
  have hs := ps_pos hf hj
  have hq : 0 ≤ allMass (xy z) := sum_nonneg (fun _ _ => norm2_nn _)
  rw [hw,hd] at hu
  have hr : 0 < r := by
    by_contra! hr'
    have he := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg kpos.le hq)
        (mul_nonpos_of_nonpos_of_nonneg hr' hv.le)) hs.le
    exact not_le_of_gt (sq_pos_of_ne_zero (mul_ne_zero hω hv.ne')) (hu.trans he)
  have hvp : p * allMass (xy z) ≤ V μ z := by
    rw [allMass,mul_sum,V]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hl i) (norm2_nn _))
  refine ⟨hr,?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos hv 2)
  have hu' := mul_le_mul_of_nonneg_left hu hp.le
  have hv' := mul_le_mul_of_nonneg_right hvp
    (mul_nonneg (mul_nonneg (mul_nonneg kpos.le hr.le) hv.le) hs.le)
  linarith only [hu',hv']

/-- Main bound, valid for either sign of a nonzero angular frequency and
any strictly positive lower bound on the invariant weights. -/
theorem markov (hk : ∀ i j, 0 ≤ k i j)
    (hs : ∀ i j, 0 < k i j ↔ 0 < k j i)
    (hp : 0 < p) (hl : ∀ i, p ≤ μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) (hω : ω ≠ 0) :
    0 < r ∧ p*ω^2 ≤ k0*r*sigmaPS (flow μ k) ∧
      k0*r*sigmaPS (flow μ k) < k0*r*sigma (flow μ k) := by
  obtain ⟨hr,hu⟩ := pseudo_mode hk hp hl hb hz hm hω
  have hμ (i : ι) := hp.trans_le (hl i)
  have hf (i j : ι) : 0 ≤ flow μ k i j := mul_nonneg (hμ i).le (hk i j)
  have hfs (i j : ι) : 0 < flow μ k i j ↔ 0 < flow μ k j i := by
    simp only [flow,mul_pos_iff_of_pos_left (hμ i),mul_pos_iff_of_pos_left (hμ j),hs i j]
  have hj := current_exists hb (show W (flow μ k) (xy z) ≠ 0 by
    rw [(spectral hb hm).1]; exact mul_ne_zero hω (V_pos hμ hz).ne')
  exact ⟨hr,hu,mul_lt_mul_of_pos_left (sigmaPS_lt hf hfs hj) (mul_pos kpos hr)⟩

/-- The minimal mass version. If the weights are normalized this is the
minimum stationary probability. -/
theorem markov_min [Nonempty ι] (hk : ∀ i j, 0 ≤ k i j)
    (hs : ∀ i j, 0 < k i j ↔ 0 < k j i)
    (hμ : ∀ i, 0 < μ i)
    (hb : balanced (flow μ k)) (hz : z ≠ 0) (hm : mode k z r ω) (hω : ω ≠ 0) :
    0 < r ∧ (univ.inf' univ_nonempty μ)*ω^2 ≤ k0*r*sigmaPS (flow μ k) ∧
      k0*r*sigmaPS (flow μ k) < k0*r*sigma (flow μ k) := by
  have hp : 0 < univ.inf' univ_nonempty μ := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty μ
    rw [hi]
    exact hμ i
  exact markov hk hs hp (fun i => inf'_le μ (mem_univ i)) hb hz hm hω

end Five.Bridge
