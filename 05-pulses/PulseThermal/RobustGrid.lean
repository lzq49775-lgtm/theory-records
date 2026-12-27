import PulseThermal.RobustSigns
import PulseThermal.Printed

/-! The numerical lower bound uses the same test coefficient and three
sites used for localization. The final comparison includes all printed
rounding errors as well as the cost of the readout errors. -/
noncomputable section
open Set
namespace PulseThermal.Grid
open Robust
namespace Row

def triple (z : Row) : TripleBox :=
  let box := fun x => Band.range (lo x) (hi x)
  ⟨box (z.l1*S),box (z.t1*S),box (z.r1*S),box (z.l1*z.p),box (z.t1*z.p),
    box (z.r1*z.p),Band.pin z.l1,Band.pin z.t1,Band.pin z.r1⟩

def signed (z : Row) (h : ℕ) : Prop :=
  z.r1 < z.t1 ∧ z.t1 < z.l1 ∧ regular z.d z.l1 ∧ regular z.d z.t1 ∧ regular z.d z.r1 ∧
  test z.d z.p z.cM z.eLo z.t1 z.l1 ∧ test z.d z.p z.cM z.eLo z.t1 z.r1 ∧
  z.triple.plate h

instance (z : Row) (h : ℕ) : Decidable (z.signed h) := by
  unfold signed
  infer_instance

variable {z : Row} {h : ℕ}

theorem evidence (hc : z.Certified) (ht : z.signed h) :
    ∃ s : Sites, s.Minorant (v z.d) (v z.p) (v z.cM) (v z.eLo) ∧ z.triple.Covers s (v z.p) := by
  obtain ⟨hr,hl,l1,t1,r1,hx,hy,_⟩ := ht
  let s : Sites := ⟨point z.l1,point z.t1,point z.r1,(point_mem l1.1).1,point_anti hl,
    point_anti hr,(point_mem r1.1).2⟩
  have bound {a : ℕ} (ha : regular z.d a) (h1 : test z.d z.p z.cM z.eLo z.t1 a) :
      2*v z.eLo ≤ Timing.gap (v z.d) (v z.p) (v z.cM) (point a) := by
    have h2 := (box (p := z.p) hc.1 h1.1 ha ha (left_mem_Icc.mpr le_rfl)).1
    have h3 := wstrict.mpr h1.2.2
    rw [wadd,wscale,add] at h3
    unfold lower at h2
    linarith only [h2,h3]
  have hp : Timing.gap (v z.d) (v z.p) (v z.cM) (point z.t1) ≤ 0 :=
    (box (p := z.p) hc.1 hx.1 t1 t1 (left_mem_Icc.mpr le_rfl)).2.trans
      (sub_nonpos.mpr (wmono.mpr hx.2.1))
  have log (a : ℕ) : (Band.pin a).Holds (-Real.log (point a)) := by
    rw [point,Real.log_exp,neg_neg]
    exact Band.pinned _
  exact ⟨s,⟨hc.1,hc.2.1,bound l1 hx,hp,bound r1 hy⟩,
    ⟨Band.contains (decay_grid z.l1),Band.contains (decay_grid z.t1),
    Band.contains (decay_grid z.r1),Band.contains (exponential_grid z.l1 z.p),
    Band.contains (exponential_grid z.t1 z.p),Band.contains (exponential_grid z.r1 z.p),
    log _,log _,log _⟩⟩

theorem signed_lower (hc : z.Certified) (ht : z.signed h)
    {u y q : ℝ} (hu : u ∈ Icc 0 (v h)) (hy : y ∈ Icc 0 (v h)) (hq : q ∈ OpenUnit) :
    v z.eLo + v z.cM*u + (v z.d-1+v z.cM)*y ≤ Robust.risk (v z.d) q u y := by
  obtain ⟨s,hM,hT⟩ := evidence hc ht
  have ph := ht.2.2.2.2.2.2.2
  exact hM.lower hu.1 hy.1 (hT.good hc.2.1 ph hu hy) hq

/-- One-sided rounding comparisons. The coefficient errors are at most
10 to the power -10 in the unfavorable direction. -/
def rounding (z : Row) (w : Printed) (h r : ℕ) : Prop :=
  c10 w.early ≤ z.cM + c10 1 ∧ c10 w.last + S ≤ z.d + z.cM + c10 1 ∧
  S*(u9 w.bound) + c10 1*(h+h) ≤ S*(z.eLo + r)

instance (z : Row) (w : Printed) (h r : ℕ) : Decidable (z.rounding w h r) := by
  unfold rounding
  infer_instance

theorem readout {d p A B C U : ℝ} (hf : AffineBound d p A B C U) (hb : 0 ≤ B) (hC : 0 ≤ C)
    (μ : Law) {m n u y : ℝ} (hm : |m-μ.mean| ≤ y) (hn : |n-μ.moment p| ≤ u) :
    |μ.peak d - (A+B*(1-n)-C*(1-m))| ≤ U+B*u+C*y := by
  have he := hf μ
  rw [Law.step_one,Law.step_eq] at he
  rcases abs_le.mp hm with ⟨h1,h2⟩
  rcases abs_le.mp hn with ⟨h3,h4⟩
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_left h2 hC,mul_le_mul_of_nonneg_left h3 hb]
  · linarith only [(abs_le.mp he).2,mul_le_mul_of_nonneg_left h1 hC,mul_le_mul_of_nonneg_left h4 hb]

/-- The estimate and its excess over the best possible worst-case error,
uniformly on a square of independent readout tolerances. -/
def bounded (d p A B C U H R : ℝ) : Prop :=
  p ∈ OpenUnit ∧ ∀ u ∈ Icc 0 H, ∀ y ∈ Icc 0 H,
    (∀ μ : Law, ∀ m n : ℝ, |m-μ.mean| ≤ y → |n-μ.moment p| ≤ u →
       |μ.peak d - (A+B*(1-n)-C*(1-m))| ≤ U+B*u+C*y) ∧
    ∀ q ∈ OpenUnit, U+B*u+C*y ≤ Robust.risk d q u y + R

def noisy (z : Row) (w : Printed) (h r : ℕ) : Prop :=
  bounded (v z.d) (v (p12 w.first)) (v (c10 w.dc)) (v (c10 w.early)) (v (c10 w.last))
    (v (u9 w.bound)) (v h) (v r)

theorem noisy_sound {w : Printed} {r : ℕ} (hc : z.Certified) (hp : w.certified (v z.d))
    (ht : z.signed h) (hr : z.rounding w h r) : z.noisy w h r := by
  refine ⟨hp.1,fun u hu y hy =>
    ⟨fun μ _ _ hm hn => readout hp.2.2 (nn _) hp.2.1.le μ hm hn,?_⟩⟩
  intro q hq
  have h0 := signed_lower hc ht hu hy hq
  have h1 := mono.mpr hr.1
  have h2 := mono.mpr hr.2.1
  have h3 := wmono.mpr hr.2.2
  rw [add] at h1
  rw [add,add,add,base] at h2
  rw [wadd,wscale,wmul,wscale,add,add] at h3
  linarith only [h0,h3,mul_le_mul_of_nonneg_right h1 hu.1,
    mul_le_mul_of_nonneg_right h2 hy.1,mul_le_mul_of_nonneg_left hu.2 (nn (c10 1)),
    mul_le_mul_of_nonneg_left hy.2 (nn (c10 1))]

end Row
end PulseThermal.Grid
