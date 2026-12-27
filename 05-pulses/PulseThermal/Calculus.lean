import PulseThermal.Model

/-! Sign propagation by elementary mean-value arguments. The function being
tested can have singular derivatives at one or both endpoints. -/

noncomputable section
open Set
namespace PulseThermal

theorem mvt {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    ∃ z ∈ Ioo a b, f b - f a = g z * (b - a) := by
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f g hab hc hd
  exact ⟨z, hz, ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

theorem witness_le {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (he : f b ≤ f a) :
    ∃ z ∈ Ioo a b, g z ≤ 0 := by
  obtain ⟨z, hz, heq⟩ := mvt hab hc hd
  refine ⟨z, hz, le_of_not_gt fun h => ?_⟩
  linarith [mul_pos h (sub_pos.mpr hab)]

theorem witness_ge {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) (he : f a ≤ f b) :
    ∃ z ∈ Ioo a b, 0 ≤ g z := by
  obtain ⟨z, hz, heq⟩ := mvt hab hc hd
  refine ⟨z, hz, le_of_not_gt fun h => ?_⟩
  linarith [mul_neg_of_neg_of_pos h (sub_pos.mpr hab)]

/-- Derivative known on the open interval, function continuous through
the right endpoint. -/
structure RightJet (f g : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Ioc 0 1)
  diff : ∀ x ∈ OpenUnit, HasDerivAt f (g x) x

theorem rightJet_of_deriv {f g : ℝ → ℝ}
    (h : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x) : RightJet f g :=
  ⟨fun x hx => (h x hx.1).continuousAt.continuousWithinAt, fun x hx => h x hx.1⟩

theorem RightJet.pos_of_neg {f g : ℝ → ℝ} (h : RightJet f g) (h1 : f 1 = 0)
    (hg : ∀ x ∈ OpenUnit, g x < 0) {x : ℝ} (hx : x ∈ OpenUnit) : 0 < f x := by
  by_contra! hn
  obtain ⟨t, ht, he⟩ := witness_ge hx.2
    (h.cont.mono fun _ hy => ⟨hx.1.trans_le hy.1, hy.2⟩)
    (fun z hz => h.diff z ⟨hx.1.trans hz.1, hz.2⟩) (hn.trans h1.ge)
  exact not_lt_of_ge he (hg t ⟨hx.1.trans ht.1, ht.2⟩)

theorem RightJet.neg_of_pos {f g : ℝ → ℝ} (h : RightJet f g) (h1 : f 1 = 0)
    (hg : ∀ x ∈ OpenUnit, 0 < g x) {x : ℝ} (hx : x ∈ OpenUnit) : f x < 0 := by
  by_contra! hn
  obtain ⟨t, ht, he⟩ := witness_le hx.2
    (h.cont.mono fun _ hy => ⟨hx.1.trans_le hy.1, hy.2⟩)
    (fun z hz => h.diff z ⟨hx.1.trans hz.1, hz.2⟩) (h1.le.trans hn)
  exact not_lt_of_ge he (hg t ⟨hx.1.trans ht.1, ht.2⟩)

/-- No pair of ordered points with nonpositive then nonnegative values. -/
def Down (g : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ∈ OpenUnit → y ∈ OpenUnit → x < y → g x ≤ 0 → 0 ≤ g y → False

def Up (g : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ∈ OpenUnit → y ∈ OpenUnit → x < y → 0 ≤ g x → g y ≤ 0 → False

theorem RightJet.up {f g : ℝ → ℝ} (h : RightJet f g) (h1 : f 1 = 0)
    (hg : Down g) : Up f := by
  intro x y hx hy hxy hx0 hy0
  obtain ⟨u, hu, hu0⟩ := witness_le hxy
    (h.cont.mono fun _ hz => ⟨hx.1.trans_le hz.1, hz.2.trans hy.2.le⟩)
    (fun z hz => h.diff z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩) (hy0.trans hx0)
  obtain ⟨v, hv, hv0⟩ := witness_ge hy.2
    (h.cont.mono fun _ hz => ⟨hy.1.trans_le hz.1, hz.2⟩)
    (fun z hz => h.diff z ⟨hy.1.trans hz.1, hz.2⟩) (hy0.trans h1.ge)
  exact hg ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ ⟨hy.1.trans hv.1, hv.2⟩
    (hu.2.trans hv.1) hu0 hv0

theorem down_from_left {f g : ℝ → ℝ} (h : RightJet f g) (h1 : f 1 = 0)
    (hg : Up g) {x y : ℝ} (hx : 0 ≤ x) (hy : y ∈ OpenUnit) (hxy : x < y)
    (hc : ContinuousOn f (Icc x y)) (hx0 : f x ≤ 0) (hy0 : 0 ≤ f y) : False := by
  obtain ⟨u, hu, hu0⟩ := witness_ge hxy hc
    (fun z hz => h.diff z ⟨hx.trans_lt hz.1, hz.2.trans hy.2⟩) (hx0.trans hy0)
  obtain ⟨v, hv, hv0⟩ := witness_le hy.2
    (h.cont.mono fun _ hz => ⟨hy.1.trans_le hz.1, hz.2⟩)
    (fun z hz => h.diff z ⟨hy.1.trans hz.1, hz.2⟩) (h1.le.trans hy0)
  exact hg ⟨hx.trans_lt hu.1, hu.2.trans hy.2⟩ ⟨hy.1.trans hv.1, hv.2⟩
    (hu.2.trans hv.1) hu0 hv0

theorem RightJet.down {f g : ℝ → ℝ} (h : RightJet f g) (h1 : f 1 = 0)
    (hg : Up g) : Down f := by
  intro x y hx hy hxy
  exact down_from_left h h1 hg hx.1.le hy hxy
    (h.cont.mono fun _ hz => ⟨hx.1.trans_le hz.1, hz.2.trans hy.2.le⟩)

theorem mono_from_deriv {f g : ℝ → ℝ} (hd : ∀ x ∈ OpenUnit, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ OpenUnit, 0 < g x) : StrictMonoOn f OpenUnit := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact hg x (interior_subset hx)

theorem anti_from_deriv {f g : ℝ → ℝ} (hd : ∀ x ∈ OpenUnit, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ OpenUnit, g x < 0) : StrictAntiOn f OpenUnit := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [(hd x (interior_subset hx)).deriv]
  exact hg x (interior_subset hx)

end PulseThermal
