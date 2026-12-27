import PulseThermal.RateSupport

/-! The exact box-noise penalty for arbitrary times and estimators. -/

noncomputable section
open Set
namespace PulseThermal.Free

def cost (b c e : ℝ) := (|b|+|c|)*e

variable {d u v e r a b c : ℝ}

theorem edge (b : ℝ) (he : 0 ≤ e) :
    ∃ x : ℝ, |x| ≤ 2*e ∧ b*x = -2*|b| * e := by
  have h : 0 ≤ 2*e := by positivity
  rcases le_total 0 b with hb|hb
  · exact ⟨-(2*e),by rw [abs_neg,abs_of_nonneg h],by rw [abs_of_nonneg hb]; ring⟩
  exact ⟨2*e,(abs_of_nonneg h).le,by rw [abs_of_nonpos hb]; ring⟩

theorem noisy.plane_bound (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (he : 0 ≤ e)
    (h : noisy d u v e r) : ∃ a b c, ∀ x ∈ UnitSeg,
      |kernel d x - plane u v a b c x| ≤ r-cost b c e := by
  obtain ⟨b,c,hs⟩ := h.support
  obtain ⟨k,hk,ek⟩ := edge b he
  obtain ⟨l,hl,el⟩ := edge c he
  let g := fun x : ℝ => kernel d x - b*x^u - c*x^v
  have hg (μ ν : Law) (hm : μ.Physical) (hn : ν.Physical) :
      μ.avg g-ν.avg g ≤ 2*(r-cost b c e) := by
    let t : Point := ⟨μ.moment u-ν.moment u+k,μ.moment v-ν.moment v+l,μ.peak d-ν.peak d⟩
    have ht : t ∈ orbit d u v e :=
      ⟨μ,ν,hm,hn,by simpa only [t,add_sub_cancel_left] using hk,
        by simpa only [t,add_sub_cancel_left] using hl,rfl⟩
    have hh := hs t ht
    simp only [t,g,Law.avg_sub,Law.avg_scale,Law.moment,Law.peak,cost] at hh ⊢
    linarith only [hh,ek,el]
  obtain ⟨a,ha⟩ := center g _ hg
  refine ⟨a,b,c,?_⟩
  have hcont : Continuous (fun x : ℝ => |kernel d x - plane u v a b c x|) :=
    ((continuous_kernel hd).sub ((continuous_const.add
      (continuous_const.mul (Real.continuous_rpow_const hu.le))).add
      (continuous_const.mul (Real.continuous_rpow_const hv.le)))).abs
  have sub : OpenUnit ⊆ {x : ℝ | |kernel d x - plane u v a b c x| ≤ r-cost b c e} := by
    intro x hx
    change |kernel d x - plane u v a b c x| ≤ r-cost b c e
    rw [show kernel d x-plane u v a b c x = g x-a by unfold g plane; ring]
    exact ha x hx
  have hh := closure_minimal sub (isClosed_le hcont continuous_const)
  rw [show closure OpenUnit = UnitSeg from closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hh
  exact fun _ hx => hh hx

theorem noisy_safe (h : ∀ x ∈ UnitSeg, |kernel d x - plane u v a b c x| ≤ r-cost b c e)
    (μ : Law) {x y : ℝ} (hx : |x-μ.moment u| ≤ e) (hy : |y-μ.moment v| ≤ e) :
    |μ.peak d-(a+b*x+c*y)| ≤ r := by
  have lo := μ.avg_mono (f := fun _ => -(r-cost b c e))
    (g := fun x => kernel d x - plane u v a b c x) (fun x hx => (abs_le.mp (h x hx)).1)
  have hi := μ.avg_mono (g := fun _ => r-cost b c e)
    (f := fun x => kernel d x - plane u v a b c x) (fun x hx => (abs_le.mp (h x hx)).2)
  simp only [plane,Law.avg_sub,Law.avg_add,Law.avg_const,Law.avg_scale] at lo hi
  have hh : |μ.peak d-(a+b*μ.moment u+c*μ.moment v)| ≤ r-cost b c e := abs_le.mpr ⟨lo,hi⟩
  have h1 : |b*(x-μ.moment u)| ≤ |b| * e := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h2 : |c*(y-μ.moment v)| ≤ |c| * e := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  unfold cost at hh
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp h1,abs_le.mp h2]

theorem noisy_affine (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) (he : 0 ≤ e) :
    noisy d u v e r ↔ ∃ a b c, ∀ x ∈ UnitSeg,
    |kernel d x - plane u v a b c x| ≤ r-cost b c e := by
  refine ⟨fun h => h.plane_bound hd hu hv he,?_⟩
  rintro ⟨a,b,c,h⟩
  exact ⟨fun x y => a+b*x+c*y,fun μ _ _ _ hx hy => noisy_safe h μ hx hy⟩

def noiseBounds (d e : ℝ) : Set ℝ :=
  {r | ∃ u v, 0 < u ∧ u < v ∧ noisy d u v e r}

def optimum (d e : ℝ) := sInf (noiseBounds d e)

end PulseThermal.Free
