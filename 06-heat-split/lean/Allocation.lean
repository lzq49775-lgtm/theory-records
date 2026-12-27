import Physical

/-!
Global optimality of an equal corrected-score split. Outside the price class,
the two identical branches construction produces a strict local minimum,
including an explicit rational example.
-/
noncomputable section
namespace AMTD
open HeatSplit Set Filter
open scoped Topology

def revenue (l r : List Stage) (W x : ℝ) := V l x + V r (W-x)

theorem tangent {D : Set ℝ} {f : ℝ → ℝ} {x y m : ℝ}
    (hc : StrictConcaveOn ℝ D f) (hx : x ∈ D) (hy : y ∈ D) (hxy : y ≠ x)
    (hm : HasDerivAt f m x) : f y - f x < m * (y - x) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · have hs := hc.lt_slope_of_hasDerivAt hy hx h hm
    rw [slope_def_field] at hs
    linarith only [(lt_div_iff₀ (sub_pos.mpr h)).mp hs]
  · have hs := hc.slope_lt_of_hasDerivAt hx hy h hm
    rw [slope_def_field] at hs
    exact (div_lt_iff₀ (sub_pos.mpr h)).mp hs

def Priced (l : List Stage) : Prop :=
  l ≠ [] ∧ Positive (l.map Stage.price) ∧ Allowed (l.map Stage.price)

/-- Any convex set of feasible splits, including open intervals. -/
theorem unique_best {l r : List Stage} {W x : ℝ} {D : Set ℝ}
    (hl : Priced l) (hr : Priced r) (hD : Convex ℝ D)
    (hg : ∀ z ∈ D, Good l z ∧ Good r (W-z))
    (hx : x ∈ D) (he : (run l x).C = (run r (W-x)).C) :
    ∀ y ∈ D, y ≠ x → revenue l r W y < revenue l r W x := by
  let E : Set ℝ := {z | W-z ∈ D}
  have hE : Convex ℝ E := by
    intro u hu v hv a b ha hb hab
    change W-(a*u+b*v) ∈ D
    have h := hD (show W-u ∈ D from hu) (show W-v ∈ D from hv) ha hb hab
    have h' : W-(a*u+b*v) = a*(W-u)+b*(W-v) := by
      linarith only [congrArg (fun t => t*W) hab]
    rw [h']
    exact h
  have flip : ∀ z ∈ D, W-z ∈ E := by
    intro z hz
    change W-(W-z) ∈ D
    rwa [sub_sub_cancel]
  have hgr : ∀ z ∈ E, Good r z := by
    intro z hz
    simpa only [sub_sub_cancel] using (hg (W-z) hz).2
  have hL := strict_concavity hD (fun z hz => (hg z hz).1) hl.1 hl.2.1 hl.2.2
  have hR := strict_concavity hE hgr hr.1 hr.2.1 hr.2.2
  intro y hy hne
  have h₁ := tangent hL hx hy hne (marginal (hg x hx).1)
  have h₂ := tangent hR (flip x hx) (flip y hy)
    (by intro h; exact hne (by linarith only [h])) (marginal (hg x hx).2)
  rw [he] at h₁
  unfold revenue
  linarith only [h₁,h₂]

def twin (l : List Stage) := revenue l l 2

theorem twin_first {l : List Stage} {x : ℝ} (hx : Good l x) (hy : Good l (2-x)) :
    HasDerivAt (twin l) (deriv (V l) x - deriv (V l) (2-x)) x := by
  have hf := (marginal hx).differentiableAt.hasDerivAt
  have hg := (marginal hy).differentiableAt.hasDerivAt
  convert hf.add (hg.comp x (HasDerivAt.const_sub 2 (hasDerivAt_id' x))) using 1
  ring

theorem twin_derivatives {l : List Stage} (hu : UnitHot l 1) :
    (run l 1).C = (run l (2-1)).C ∧ HasDerivAt (twin l) 0 1 ∧
    HasDerivAt (deriv (twin l)) (2 * deriv (deriv (V l)) 1) 1 := by
  have he : (2:ℝ)-1 = 1 := by norm_num
  have hne : ∀ᶠ x in 𝓝 (1:ℝ), UnitHot l (2-x) := by
    have hc : ContinuousAt (fun x : ℝ => 2-x) 1 := by fun_prop
    exact hc.eventually (show ∀ᶠ y in 𝓝 ((2:ℝ)-1), UnitHot l y by rw [he]; exact unit_near hu)
  have hf : deriv (twin l) =ᶠ[𝓝 (1:ℝ)] fun x => deriv (V l) x - deriv (V l) (2-x) := by
    filter_upwards [unit_near hu,hne] with x hx hy
    exact (twin_first hx.1 hy.1).deriv
  have h₁ := twin_first hu.1 hne.self_of_nhds.1
  rw [he,sub_self] at h₁
  refine ⟨by rw [he],h₁,?_⟩
  have hd := (jet_identity hu.1).1.2.hasDerivAt
  have hg := (jet_identity hne.self_of_nhds.1).1.2.hasDerivAt
  have hh := hd.sub (hg.comp 1 (HasDerivAt.const_sub 2 (hasDerivAt_id' 1)))
  apply HasDerivAt.congr_of_eventuallyEq _ hf
  convert hh using 1
  rw [he]
  ring

/-- Strict local minimum in a full open neighborhood of feasible splits. -/
def TwinMinimum (l : List Stage) : Prop :=
  (run l 1).C = (run l (2-1)).C ∧ HasDerivAt (twin l) 0 1 ∧
  0 < deriv (deriv (twin l)) 1 ∧
  ∀ᶠ x in 𝓝 (1:ℝ), 0 < x ∧ x < 2 ∧ approaches l x ∧ approaches l (2-x) ∧
    (x ≠ 1 → twin l 1 < twin l x)

theorem twin_minimum {l : List Stage} (hu : UnitHot l 1)
    (hp : 0 < deriv (deriv (V l)) 1) : TwinMinimum l := by
  obtain ⟨a,b,h1,hg,hc⟩ := convex_near hu hp
  obtain ⟨he,hf,hd⟩ := twin_derivatives hu
  refine ⟨he,hf,by rw [hd.deriv]; positivity,?_⟩
  have h₁ : ∀ᶠ x in 𝓝 (1:ℝ), x ∈ Ioo a b := isOpen_Ioo.mem_nhds h1
  have h₂ : ∀ᶠ x in 𝓝 (1:ℝ), 2-x ∈ Ioo a b := by
    have h : ContinuousAt (fun x : ℝ => 2-x) 1 := by fun_prop
    exact h.eventually (isOpen_Ioo.mem_nhds (by norm_num; exact h1))
  filter_upwards [h₁,h₂] with x hx hy
  refine ⟨(hw_hd (hg _ hx).1).1,sub_pos.mp (hw_hd (hg _ hy).1).1,
    unit_approaches (hg _ hx),unit_approaches (hg _ hy),?_⟩
  intro hn
  have hne : x ≠ 2-x := fun h => hn (by linarith only [h])
  have ht := hc.2 hx hy hne (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at ht
  rw [show (1:ℝ)/2*x+1/2*(2-x) = 1 by ring] at ht
  unfold twin revenue
  rw [show (2:ℝ)-1 = 1 by norm_num]
  linarith only [ht]

/-- Every forbidden price vector yields a strict local minimum on a pair of
identical finite branches, with genuinely equal marginal revenues. -/
theorem violation_minimum {ps : List ℝ} (h : ¬ Allowed ps) :
    ∃ l : List Stage, l.map Stage.price = ps ∧ FiniteUnit l ∧ TwinMinimum l := by
  obtain ⟨l,hl,hk,hu,hp⟩ := finite_violation h
  exact ⟨l,hl,hk,twin_minimum hu hp⟩

end AMTD
