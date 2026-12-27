import PulseThermal.ClockRisk

/-! A continuous-time argument for crossings of two concave risk curves.
No interpolation of a numerical grid is assumed. -/
noncomputable section
open Set
namespace PulseThermal.Clock

theorem interpolate {i j : ℕ} {a b e t : ℝ} (ht : 0 < t) (he : e ∈ Icc 0 t)
    (hl : a ≤ risk i j 0) (hr : a+b*t ≤ risk i j t) : a+b*e ≤ risk i j e := by
  have hw : e/t ∈ UnitSeg := ⟨div_nonneg he.1 ht.le,(div_le_one ht).mpr he.2⟩
  have g := risk_mix (i := i) (j := j) hw le_rfl ht.le
  have hh : blend (e/t) 0 t = e := by simp [blend,ht.ne']
  rw [hh] at g
  have heq : a+b*e = blend (e/t) a (a+b*t) := by
    unfold blend
    field_simp
    ring
  rw [heq]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hw.2))
      (mul_le_mul_of_nonneg_left hr hw.1)) g

def Flips (f g : ℝ → ℝ) (z : ℝ) : Prop :=
  f z = g z ∧ ∀ e ∈ Icc (0:ℝ) 0.01, (e < z → f e < g e) ∧ (z < e → g e < f e)

theorem crossing {f g : ℝ → ℝ} {l r q : ℝ} (m : ℝ)
    (hf : ConcaveOn ℝ (Ici 0) f) (hg : ConcaveOn ℝ (Ici 0) g)
    (hl : 0 < l) (hr : l < r) (hq : r < q) (hu : q ≤ 0.01)
    (below : ∀ e ∈ Icc 0 l, f e < g e) (above : ∀ e ∈ Icc r 0.01, g e < f e)
    (steep : ∀ y ∈ Icc l r, m*(q-y) < f q-f y)
    (flat : ∀ x ∈ Icc l r, g x-g 0 < m*x) :
    ∃ z ∈ Ioo l r, Flips f g z := by
  have mono' : StrictMonoOn (fun x => f x-g x) (Icc l r) := by
    intro x hx y hy hxy
    have hx0 := hl.trans_le hx.1
    have hyq := hy.2.trans_lt hq
    have h1 := hf.slope_anti_adjacent (mem_Ici.mpr hx0.le)
      (mem_Ici.mpr (hx0.trans (hxy.trans hyq)).le) hxy hyq
    have h2 := hg.slope_anti_adjacent (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (hx0.trans hxy).le) hx0 hxy
    rw [sub_zero] at h2
    have h3 := (lt_div_iff₀ (sub_pos.mpr hyq)).mpr (steep y hy)
    have h4 := (div_lt_iff₀ hx0).mpr (flat x hx)
    have h5 := (div_lt_div_iff_of_pos_right (sub_pos.mpr hxy)).mp
      ((h2.trans_lt h4).trans (h3.trans_le h1))
    dsimp only
    linarith only [h5]
  have sub : Icc l r ⊆ interior (Ici (0:ℝ)) := by
    rw [interior_Ici]
    exact fun _ hx => hl.trans_le hx.1
  have hc := (hf.continuousOn_interior.mono sub).sub (hg.continuousOn_interior.mono sub)
  have hleft := sub_neg.mpr (below l ⟨hl.le,le_rfl⟩)
  have hright := sub_pos.mpr (above r ⟨le_rfl,hq.le.trans hu⟩)
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hr.le hc ⟨hleft.le,hright.le⟩
  change f z - g z = 0 at hz'
  have hzl : l < z := lt_of_le_of_ne hz.1 fun h => by
    subst z
    exact hleft.ne hz'
  have hzr : z < r := lt_of_le_of_ne hz.2 fun h => by
    subst z
    exact hright.ne' hz'
  refine ⟨z,⟨hzl,hzr⟩,sub_eq_zero.mp hz',?_⟩
  intro e he
  constructor
  · intro hez
    rcases le_total e l with h|h
    · exact below _ ⟨he.1,h⟩
    exact sub_neg.mp ((mono' ⟨h,hez.le.trans hz.2⟩ hz hez).trans_eq hz')
  · intro hze
    rcases le_total r e with h|h
    · exact above _ ⟨h,he.2⟩
    exact sub_pos.mp (hz'.symm.trans_lt (mono' hz ⟨hz.1.trans hze.le,h⟩ hze))

end PulseThermal.Clock
