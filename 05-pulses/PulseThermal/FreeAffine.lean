import PulseThermal.Dual

/-! Recovery from two arbitrary time samples. The two scalar separation
steps use convex combinations of pairs of finite physical spectra. This
reduces a uniform guarantee for an arbitrary estimator to an affine one. -/

noncomputable section
open Set
namespace PulseThermal.Free

/-- Remove one exact observation from an information inequality. -/
theorem eliminate (g h k : ℝ → ℝ) (B : ℝ)
    (H : ∀ μ ν : Law, μ.Physical → ν.Physical → μ.avg g = ν.avg g →
      μ.avg h = ν.avg h → μ.avg k - ν.avg k ≤ B) :
    ∃ b : ℝ, ∀ μ ν : Law, μ.Physical → ν.Physical → μ.avg g = ν.avg g →
        μ.avg (fun x => k x - b*h x) - ν.avg (fun x => k x - b*h x) ≤ B := by
  let S : Set (Law × Law) := {t | t.1.Physical ∧ t.2.Physical ∧ t.1.avg g = t.2.avg g}
  let X := fun (t : Law × Law) => t.1.avg h - t.2.avg h
  let Y := fun (t : Law × Law) => t.1.avg k - t.2.avg k
  have aux : ∃ b : ℝ, ∀ t ∈ S, Y t ≤ B + b * (X t - 0) := by
    by_cases hr : ∃ j ∈ S, 0 < X j
    · have hl : ∃ i ∈ S, X i < 0 := by
        obtain ⟨⟨μ,ν⟩,⟨hm,hn,e⟩,hx⟩ := hr
        exact ⟨(ν,μ),⟨hn,hm,e.symm⟩,sub_neg.mpr (sub_pos.mp hx)⟩
      apply support_line S X Y 0 B hl hr
      rintro ⟨μ,ν⟩ ⟨hm,hn,e⟩ ⟨ρ,σ⟩ ⟨hr',hs,e'⟩ w hw hzero
      have hh := H (μ.mix ρ hw) (ν.mix σ hw) (Law.mix_physical hm hr' hw)
        (Law.mix_physical hn hs hw)
      simp only [Law.mix_avg] at hh
      dsimp only at e e'
      rw [e,e'] at hh
      unfold X blend at hzero
      unfold Y blend
      dsimp only at hzero ⊢
      unfold blend at hh
      have hres := hh rfl (by linarith only [hzero])
      linarith only [hres]
    · refine ⟨0,?_⟩
      rintro ⟨μ,ν⟩ ⟨hm,hn,e⟩
      have he : μ.avg h = ν.avg h := by
        rcases lt_trichotomy (μ.avg h) (ν.avg h) with hlt | he | hgt
        · exact (hr ⟨(ν,μ),⟨hn,hm,e.symm⟩,sub_pos.mpr hlt⟩).elim
        · exact he
        · exact (hr ⟨(μ,ν),⟨hm,hn,e⟩,sub_pos.mpr hgt⟩).elim
      rw [zero_mul,add_zero]
      exact H _ _ hm hn e he
  obtain ⟨b,hb⟩ := aux
  refine ⟨b,fun μ ν hm hn e => ?_⟩
  have hb' := hb (μ,ν) ⟨hm,hn,e⟩
  dsimp [Y,X] at hb'
  rw [Law.avg_sub,Law.avg_sub,Law.avg_scale,Law.avg_scale]
  linarith only [hb']

theorem atom {x : ℝ} (hx : x ∈ OpenUnit) :
    ∃ μ : Law, μ.Physical ∧ ∀ f : ℝ → ℝ, μ.avg f = f x := by
  have h := Ioo_subset_Icc_self hx
  refine ⟨Law.pair h h (show (0:ℝ) ∈ UnitSeg from ⟨le_rfl,zero_le_one⟩),?_,?_⟩
  · intro i
    simp only [Law.pair,ite_self]
    exact hx
  · intro f
    rw [Law.pair_avg]
    ring

theorem center (k : ℝ → ℝ) (r : ℝ)
    (h : ∀ μ ν : Law, μ.Physical → ν.Physical → μ.avg k - ν.avg k ≤ 2*r) :
    ∃ a : ℝ, ∀ x ∈ OpenUnit, |k x - a| ≤ r := by
  let S := k '' OpenUnit
  have ne : S.Nonempty := ⟨_,(1/2:ℝ),by constructor <;> norm_num,rfl⟩
  have upper (x : ℝ) (hx : x ∈ OpenUnit) : k x + 2*r ∈ upperBounds S := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨μ,hm,em⟩ := atom hy
    obtain ⟨ν,hn,en⟩ := atom hx
    have hh := h μ ν hm hn
    rw [em,en] at hh
    linarith only [hh]
  have bound : BddAbove S := ⟨_,upper (1/2) (by constructor <;> norm_num)⟩
  refine ⟨sSup S-r,fun x hx => ?_⟩
  have hl := csSup_le ne (upper x hx)
  have hu : k x ≤ sSup S := le_csSup bound ⟨x,hx,rfl⟩
  rw [abs_le]
  constructor <;> linarith only [hl,hu]

/-- Positive times in units of the period. No upper limit on either time. -/
def plane (u v a b c x : ℝ) := a + b*x^u + c*x^v

def achievable (d u v r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ → ℝ, ∀ μ : Law, μ.Physical →
    |μ.peak d - f (μ.moment u) (μ.moment v)| ≤ r

theorem affine {d u v r : ℝ} (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    achievable d u v r ↔ ∃ a b c, ∀ x ∈ UnitSeg,
      |kernel d x - plane u v a b c x| ≤ r := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨c,hc⟩ := eliminate (fun x => x^u) (fun x => x^v) (kernel d) (2*r)
      (by
        intro μ ν hm hn eg eh
        have h1 := (abs_le.mp (h μ hm)).2
        have h2 := (abs_le.mp (h ν hn)).1
        unfold Law.moment Law.peak at h1 h2
        rw [eg,eh] at h1
        linarith only [h1,h2])
    obtain ⟨b,hb⟩ := eliminate (fun _ => 0) (fun x => x^u)
      (fun x => kernel d x - c*x^v) (2*r) (fun μ ν hm hn _ => hc μ ν hm hn)
    obtain ⟨a,ha⟩ := center _ r (fun μ ν hm hn => hb μ ν hm hn (by rw [Law.avg_const,Law.avg_const]))
    refine ⟨a,b,c,?_⟩
    have hcont : Continuous (fun x : ℝ => |kernel d x - plane u v a b c x|) :=
      ((continuous_kernel hd).sub ((continuous_const.add
        (continuous_const.mul (Real.continuous_rpow_const hu.le))).add
          (continuous_const.mul (Real.continuous_rpow_const hv.le)))).abs
    have sub : OpenUnit ⊆ {x : ℝ | |kernel d x - plane u v a b c x| ≤ r} := by
      intro x hx
      change |kernel d x - plane u v a b c x| ≤ r
      rw [show kernel d x - plane u v a b c x = kernel d x - c*x^v - b*x^u - a by unfold plane; ring]
      exact ha x hx
    have hh := closure_minimal sub (isClosed_le hcont continuous_const)
    rw [show closure OpenUnit = UnitSeg from closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hh
    exact fun _ hx => hh hx
  · rintro ⟨a,b,c,h⟩
    refine ⟨fun x y => a+b*x+c*y,fun μ _ => ?_⟩
    have lo := μ.avg_mono (f := fun _ => -r)
      (g := fun x => kernel d x - plane u v a b c x) (fun x hx => (abs_le.mp (h x hx)).1)
    have hi := μ.avg_mono (g := fun _ => r)
      (f := fun x => kernel d x - plane u v a b c x) (fun x hx => (abs_le.mp (h x hx)).2)
    simp only [plane,Law.avg_sub,Law.avg_add,Law.avg_const,Law.avg_scale] at lo hi
    exact abs_le.mpr ⟨lo,hi⟩

end PulseThermal.Free
