import PulseThermal.FreeAffine
import PulseThermal.Half
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope

/-! The fixed clock has twenty ticks in one period. Each reading has
an independent deterministic error bounded by e times the DC gain. -/
noncomputable section
open Set
namespace PulseThermal.Clock

def ticks (i : ℕ) : ℝ := (i:ℝ)/20
def see (i : ℕ) (μ : Law) : ℝ := μ.moment (ticks i)
def feasible (i j : ℕ) (e x y : ℝ) (μ : Law) : Prop :=
  μ.Physical ∧ |x - see i μ| ≤ e ∧ |y - see j μ| ≤ e

def safe (i j : ℕ) (e r : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ μ : Law, ∀ x y : ℝ, feasible i j e x y μ → |μ.peak (1/2)-f x y| ≤ r

def possible (i j : ℕ) (e : ℝ) : Set ℝ :=
  {k | ∃ μ ν : Law, μ.Physical ∧ ν.Physical ∧
    |see i μ - see i ν| ≤ 2*e ∧ |see j μ - see j ν| ≤ 2*e ∧
    2*k ≤ μ.peak (1/2)-ν.peak (1/2)}

def risk (i j : ℕ) (e : ℝ) : ℝ := sSup (possible i j e)

variable {i j : ℕ} {e r x y k : ℝ}

theorem peak_box (μ : Law) : μ.peak (1/2) ∈ Icc 0 1 := by
  have h : μ.avg (fun _ => 0) ≤ μ.peak (1/2) ∧ μ.peak (1/2) ≤ μ.avg (fun _ => 1) := by
    constructor
    · apply μ.avg_mono
      intro z hz
      rw [Half.eval hz]
      have := Real.rpow_nonneg hz.1 (1/2:ℝ)
      positivity
    · apply μ.avg_mono
      intro z hz
      rw [Half.eval hz]
      have hc := Real.rpow_nonneg hz.1 (1/2:ℝ)
      exact div_le_one_of_le₀ (le_add_of_nonneg_right hc) (by positivity)
  simpa only [Law.avg_const] using h

theorem bounded (i j : ℕ) (e : ℝ) : BddAbove (possible i j e) := by
  refine ⟨1,?_⟩
  rintro k ⟨μ,ν,_,_,_,_,hk⟩
  linarith only [hk,(peak_box μ).2,(peak_box ν).1]

theorem nonempty (i j : ℕ) (he : 0 ≤ e) : (possible i j e).Nonempty := by
  obtain ⟨μ,hm,_⟩ := Free.atom Half.unit
  exact ⟨0,μ,μ,hm,hm,by simpa using he,by simpa using he,by simp⟩

theorem lower (h : k ∈ possible i j e) : k ≤ risk i j e :=
  le_csSup (bounded i j e) h

theorem safe.bound {f : ℝ → ℝ → ℝ} (h : safe i j e r f) (he : 0 ≤ e) :
    risk i j e ≤ r := by
  apply csSup_le (nonempty i j he)
  rintro k ⟨μ,ν,hm,hn,hx,hy,hk⟩
  have mid {a b : ℝ} (hz : |a-b| ≤ 2*e) :
      |(a+b)/2-a| ≤ e ∧ |(a+b)/2-b| ≤ e := by
    rcases abs_le.mp hz with ⟨h1,h2⟩
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1,h2]
  have hp := h μ _ _ ⟨hm,(mid hx).1,(mid hy).1⟩
  have hq := h ν _ _ ⟨hn,(mid hx).2,(mid hy).2⟩
  linarith only [hk,(abs_le.mp hp).2,(abs_le.mp hq).1]

/-- The half diameter is the minimax radius for arbitrary functions. -/
theorem minimax (he : 0 ≤ e) :
    (∃ f, safe i j e r f) ↔ risk i j e ≤ r := by
  constructor
  · rintro ⟨_,h⟩
    exact h.bound he
  intro hr
  let S := fun x y => {z | ∃ ν, feasible i j e x y ν ∧ z = ν.peak (1/2)}
  refine ⟨fun x y => sSup (S x y)-r,?_⟩
  intro μ x y hm
  have ha : μ.peak (1/2) ∈ S x y := ⟨μ,hm,rfl⟩
  have hbd : BddAbove (S x y) := by
    refine ⟨1,?_⟩
    rintro _ ⟨ν,_,rfl⟩
    exact (peak_box ν).2
  have hmax : sSup (S x y) ≤ μ.peak (1/2) + 2*r := by
    apply csSup_le ⟨_,ha⟩
    rintro _ ⟨ν,hn,rfl⟩
    have dist {z a b : ℝ} (h : |z-a| ≤ e) (g : |z-b| ≤ e) : |a-b| ≤ 2*e := by
      rw [abs_le]
      rcases abs_le.mp h with ⟨h1,h2⟩
      rcases abs_le.mp g with ⟨g1,g2⟩
      constructor <;> linarith only [h1,h2,g1,g2]
    have ht : (ν.peak (1/2)-μ.peak (1/2))/2 ∈ possible i j e :=
      ⟨ν,μ,hn.1,hm.1,dist hn.2.1 hm.2.1,dist hn.2.2 hm.2.2,by linarith⟩
    linarith only [(lower ht).trans hr]
  rw [abs_le]
  constructor <;> linarith only [hmax,le_csSup hbd ha]

theorem mono (i j : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) : risk i j x ≤ risk i j y := by
  apply csSup_le (nonempty i j hx)
  rintro k ⟨μ,ν,hm,hn,hi,hj,hk⟩
  have h := mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 2)
  exact lower ⟨μ,ν,hm,hn,hi.trans h,hj.trans h,hk⟩

theorem mix_possible {a b w : ℝ} (hw : w ∈ UnitSeg)
    (ha : a ∈ possible i j x) (hb : b ∈ possible i j y) :
    blend w a b ∈ possible i j (blend w x y) := by
  obtain ⟨μ,ν,hm,hn,hi,hj,hk⟩ := ha
  obtain ⟨ρ,σ,hp,hq,gi,gj,gk⟩ := hb
  have wi := sub_nonneg.mpr hw.2
  have dist {t : ℕ} (h : |see t μ-see t ν| ≤ 2*x) (g : |see t ρ-see t σ| ≤ 2*y) :
      |see t (μ.mix ρ hw)-see t (ν.mix σ hw)| ≤ 2*blend w x y := by
    rw [abs_le]
    unfold see Law.moment at *
    rw [Law.mix_avg,Law.mix_avg]
    unfold blend
    rcases abs_le.mp h with ⟨h1,h2⟩
    rcases abs_le.mp g with ⟨g1,g2⟩
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h1 wi,mul_le_mul_of_nonneg_left g1 hw.1]
    · linarith only [mul_le_mul_of_nonneg_left h2 wi,mul_le_mul_of_nonneg_left g2 hw.1]
  refine ⟨_,_,Law.mix_physical hm hp hw,Law.mix_physical hn hq hw,dist hi gi,dist hj gj,?_⟩
  unfold Law.peak at hk gk ⊢
  rw [Law.mix_avg,Law.mix_avg]
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left hk wi,mul_le_mul_of_nonneg_left gk hw.1]

theorem risk_mix {w : ℝ} (hw : w ∈ UnitSeg) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    blend w (risk i j x) (risk i j y) ≤ risk i j (blend w x y) := by
  by_contra! h
  let δ := blend w (risk i j x) (risk i j y) - risk i j (blend w x y)
  have hd : 0 < δ := sub_pos.mpr h
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_lt_csSup (nonempty i j hx)
    (show risk i j x-δ/2 < sSup (possible i j x) from sub_lt_self _ (half_pos hd))
  obtain ⟨b,hb,hb'⟩ := exists_lt_of_lt_csSup (nonempty i j hy)
    (show risk i j y-δ/2 < sSup (possible i j y) from sub_lt_self _ (half_pos hd))
  have hsum : blend w (risk i j x) (risk i j y)-δ/2 ≤ blend w a b := by
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left ha'.le (sub_nonneg.mpr hw.2),
      mul_le_mul_of_nonneg_left hb'.le hw.1]
  have hg := hsum.trans (lower (mix_possible hw ha hb))
  unfold δ at hg
  linarith only [hg,h]

theorem concave (i j : ℕ) : ConcaveOn ℝ (Ici 0) (risk i j) := by
  refine ⟨convex_Ici 0,?_⟩
  intro a ha b hb u v hu hv huv
  have hw : v ∈ UnitSeg := ⟨hv,by linarith only [hu,huv]⟩
  have h := risk_mix (i := i) (j := j) hw (x := a) (y := b) ha hb
  simpa only [blend,show 1-v=u by linarith only [huv],smul_eq_mul] using h

theorem cont (i j : ℕ) : ContinuousOn (risk i j) (Ioi 0) := by
  simpa only [interior_Ici] using (concave i j).continuousOn_interior

end PulseThermal.Clock
