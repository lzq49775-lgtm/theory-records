import Swing.Bounded.Support

/-! Reduction of the design problem to a two-real compact minimum.
The supporting planes give directional inequalities without differentiating
moving extrema or the inverse cosine at its endpoints. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Swing.Cycle.Bounded

def cost (d M L : ℝ) (z : Point) := L+2*d*(1-z.1)+M*(z.1-z.2)
def objective (n : ℕ) (d M L : ℝ) (z : Point) := cost d M L z/(height n z-1)
def optimal (n : ℕ) (d M L : ℝ) (z : Point) :=
  z ∈ triangle ∧ ∀ y ∈ triangle, objective n d M L z ≤ objective n d M L y

def first (n : ℕ) (d M j : ℝ) (z : Point) := j * mult n z 0 + 2*d-M
def last (n : ℕ) (M j : ℝ) (z : Point) := -j * mult n z n-M
def fg (n : ℕ) (d M j : ℝ) (z : Point) :=
  2*j*productAt n z 1 + (2*d-M)*productAt n z 0
def lg (n : ℕ) (M j : ℝ) (z : Point) :=
  j*productAt n z 1 - M*productAt n z (-1)

variable {n : ℕ} {d M L j : ℝ} {z y : Point}

theorem exists_optimal (hn : 3 ≤ n) (d M L : ℝ) : ∃ z, optimal n d M L z := by
  have hc : Continuous (objective n d M L) := by
    apply Continuous.div
    · unfold cost; fun_prop
    · exact (continuous_height n).sub continuous_const
    · exact fun z => (sub_pos.mpr (large hn z)).ne'
  obtain ⟨z,hz,h⟩ := compact.exists_isMinOn
    (show triangle.Nonempty from ⟨(0,0),by simp [triangle]⟩) hc.continuousOn
  exact ⟨z,hz,fun _ hy => h hy⟩

theorem cost_pos (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) (hz : z ∈ triangle) :
    0 < cost d M L z :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hL
    (mul_nonneg (by positivity) (sub_nonneg.mpr hz.2.2))) (mul_nonneg hM (sub_nonneg.mpr hz.2.1))

theorem obj_pos (hn : 3 ≤ n) (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) (hz : z ∈ triangle) :
    0 < objective n d M L z := div_pos (cost_pos hd hM hL hz) (sub_pos.mpr (large hn z))

theorem obj_eq (hn : 3 ≤ n) (z : Point) (d M L : ℝ) :
    objective n d M L z * (height n z-1) = cost d M L z :=
  div_mul_cancel₀ _ (sub_pos.mpr (large hn z)).ne'

theorem direction (hn : 3 ≤ n) (ho : Odd n) (hz : optimal n d M L z)
    (hj : j = objective n d M L z) (hp : 0 < j) (hy : regular y) :
    first n d M j y * (y.1-z.1) - last n M j y * (y.2-z.2) ≤ 0 := by
  have h1 : j * (height n y-1) ≤ cost d M L y := by
    rw [hj]
    exact (le_div_iff₀ (sub_pos.mpr (large hn y))).mp (hz.2 y hy.1)
  have h2 : j * (height n z-1) = cost d M L z := by rw [hj,obj_eq hn]
  unfold first last
  unfold cost at h1 h2
  linarith only [mul_le_mul_of_nonneg_left (support hn ho hy hz.1) hp.le,h1,h2]

theorem first_eq (hn : 3 ≤ n) (hz : regular z) (d M j : ℝ) :
    first n d M j z * productAt n z 0 = fg n d M j z := by
  rw [first,mult_zero hn,fg]
  have h := zero_pos hn hz
  field_simp
  ring

theorem last_eq (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) (M j : ℝ) :
    last n M j z * productAt n z (-1) = lg n M j z := by
  rw [last,mult_last hn,lg]
  have h := bottom hn ho hz
  field_simp
  ring

theorem continuous_fg (hn : 3 ≤ n) (d M j : ℝ) : Continuous (fg n d M j) :=
  (continuous_const.mul (continuous_product hn 1)).add (continuous_const.mul (continuous_product hn 0))

theorem continuous_lg (hn : 3 ≤ n) (M j : ℝ) : Continuous (lg n M j) :=
  (continuous_const.mul (continuous_product hn 1)).sub (continuous_const.mul (continuous_product hn (-1)))

theorem continuous_first (hn : 3 ≤ n) (hz : regular z) (d M j : ℝ) :
    ContinuousAt (first n d M j) z := by
  have he : first n d M j = fun y => j*(2*(productAt n y 1 / productAt n y 0))+2*d-M :=
    funext (fun y => by rw [first,mult_zero hn])
  rw [he]
  exact ((continuousAt_const.mul (continuousAt_const.mul
    ((continuous_product hn 1).continuousAt.div (continuous_product hn 0).continuousAt
      (zero_pos hn hz).ne'))).add continuousAt_const).sub continuousAt_const

theorem continuous_last (hn : 3 ≤ n) (ho : Odd n) (hz : regular z) (M j : ℝ) :
    ContinuousAt (last n M j) z := by
  have he : last n M j = fun y => -j*(-(productAt n y 1 / productAt n y (-1)))-M :=
    funext (fun y => by rw [last,mult_last hn])
  rw [he]
  exact (continuousAt_const.mul ((continuous_product hn 1).continuousAt.div
    (continuous_product hn (-1)).continuousAt (bottom hn ho hz).ne').neg).sub continuousAt_const

theorem side_limit {f : Point → ℝ} {u v b : ℝ} (hc : ContinuousAt f z)
    (hb : 0 < b) (h : ∀ t ∈ Ioo 0 b, f (z.1+u*t,z.2+v*t) ≤ 0) :
    f z ≤ 0 := by
  let Y := fun t : ℝ => (z.1+u*t,z.2+v*t)
  have h0 : Y 0 = z := by simp [Y]
  have hc' : ContinuousAt (fun x => f (Y x)) 0 := hc.comp_of_eq
    (show ContinuousAt Y 0 by unfold Y; fun_prop) h0
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 b :=
    Filter.Eventually.and self_mem_nhdsWithin ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds)
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), f (Y x) ≤ 0 := he.mono h
  simpa only [h0] using le_of_tendsto (hc'.continuousWithinAt (s:=Ioi (0:ℝ))) hh

end PulseThermal.Swing.Cycle.Bounded
