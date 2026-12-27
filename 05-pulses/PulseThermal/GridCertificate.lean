import PulseThermal.GridBounds

/-! A finite certificate for a duty, an implementable affine estimate,
and enclosures of the exact minimax time and risk. All input fields
are natural numerators on the common scale S. -/
noncomputable section
open Set
namespace PulseThermal.Grid
open Timing

structure Row where
  d : ℕ
  p : ℕ
  c : ℕ
  e : ℕ
  pLo : ℕ
  pHi : ℕ
  eLo : ℕ
  eHi : ℕ
  l0 : ℕ
  l1 : ℕ
  l2 : ℕ
  t0 : ℕ
  t1 : ℕ
  t2 : ℕ
  r0 : ℕ
  r1 : ℕ
  r2 : ℕ
  cL : ℕ
  cM : ℕ
  cR : ℕ

namespace Row

def domain (z : Row) : Prop :=
  0 < z.d ∧ z.d < S ∧ 0 < z.p ∧ z.p < S ∧ S ≤ z.d+z.c ∧ z.e ≤ z.eHi ∧
  0 < z.pLo ∧ z.pLo < S ∧ 0 < z.pHi ∧ z.pHi < S

def ordered (z : Row) : Prop :=
  z.l1 < z.l0 ∧ z.l2 < z.l1 ∧ z.t0 < z.l2 ∧ z.t1 < z.t0 ∧ z.t2 < z.t1 ∧
  z.r0 < z.t2 ∧ z.r1 < z.r0 ∧ z.r2 < z.r1

def sites (z : Row) : Prop :=
  regular z.d z.l0 ∧ regular z.d z.l1 ∧ regular z.d z.l2 ∧
  regular z.d z.t0 ∧ regular z.d z.t1 ∧ regular z.d z.t2 ∧
  regular z.d z.r0 ∧ regular z.d z.r1 ∧ regular z.d z.r2

def cover (z : Row) : Prop :=
  safe z.d z.p z.c z.e z.eHi z.l0 z.l2 ∧ safe z.d z.p z.c z.e z.eHi z.t0 z.t2 ∧
    safe z.d z.p z.c z.e z.eHi z.r0 z.r2

def turns (z : Row) : Prop :=
  cmp z.d z.p z.c z.l0 z.l1 ∧ cmp z.d z.p z.c z.l2 z.l1 ∧
  cmp z.d z.p z.c z.t1 z.t0 ∧ cmp z.d z.p z.c z.t1 z.t2 ∧
  cmp z.d z.p z.c z.r0 z.r1 ∧ cmp z.d z.p z.c z.r2 z.r1 ∧
  cmp z.d z.p z.c z.t1 z.l1 ∧ cmp z.d z.p z.c z.t1 z.r1

def exclude (z : Row) : Prop :=
  test z.d z.p z.cM z.eLo z.t1 z.l1 ∧ test z.d z.p z.cM z.eLo z.t1 z.r1 ∧
  test z.d z.pLo z.cL z.eHi z.t1 z.l1 ∧ test z.d z.pHi z.cR z.eHi z.t1 z.r1

def valid (z : Row) : Prop :=
  z.domain ∧ z.ordered ∧ z.sites ∧ z.cover ∧ z.turns ∧ z.exclude

instance (z : Row) : Decidable (valid z) := by
  unfold valid domain ordered sites cover turns exclude
  infer_instance

variable {z : Row}

theorem enclosure (h : z.valid) :
    ∀ x ∈ UnitSeg, |difference z.d z.p z.c z.e x| ≤ v z.eHi := by
  obtain ⟨⟨d0,d1,p0,p1,hc,he,_⟩,⟨o1,o2,o3,o4,o5,o6,o7,o8⟩,
    ⟨l0,l1,l2,t0,t1,t2,r0,r1,r2⟩,⟨b1,b2,b3⟩,⟨j1,j2,j3,j4,j5,j6,j7,j8⟩,_⟩ := h
  have hd := unit d0 d1
  have hp := unit p0 p1
  have eq : difference z.d z.p z.c z.e =
      residual (v z.p) (v z.d) 1 (1+v z.e) (v z.d-1+v z.c) (-(v z.c)) := by
    funext x
    unfold difference gap residual plane
    ring
  have H {a b : ℕ} (ha : regular z.d a) (hb : regular z.d b) (hcmp : cmp z.d z.p z.c a b) :
      difference z.d z.p z.c z.e (point a) ≤ difference z.d z.p z.c z.e (point b) :=
    sub_le_sub_right (compare_gap hd hc ha hb hcmp) _
  have hzero : -(v z.eHi) ≤ difference z.d z.p z.c z.e 0 := by
    simpa [difference,gap,kernel_zero hd.1,Real.zero_rpow hp.1.ne'] using mono.mpr he
  have hone : -(v z.eHi) ≤ difference z.d z.p z.c z.e 1 := by
    simpa [difference,gap] using mono.mpr he
  refine Sampling.enclose (f := difference z.d z.p z.c z.e)
    (l := point z.l0) (a := point z.l1) (r := point z.l2)
    (s := point z.t0) (b := point z.t1) (t := point z.t2)
    (u := point z.r0) (c := point z.r1) (v := point z.r2) ?_
    (point_mem l0.1).1 (point_anti o1) (point_anti o2) (point_anti o3) (point_anti o4)
    (point_anti o5) (point_anti o6) (point_anti o7) (point_anti o8) (point_mem r2.1).2
    hzero hone (within hd hc l0 l2 b1) (within hd hc t0 t2 b2) (within hd hc r0 r2 b3)
    (H l0 l1 j1) (H l2 l1 j2) (H t1 t0 j3) (H t1 t2 j4)
    (H r0 r1 j5) (H r2 r1 j6) (H t1 l1 j7) (H t1 r1 j8)
  rw [eq]
  exact fun _ _ _ _ _ => no_alternating_residual hp hd _ _ _

theorem uniform (h : z.valid) (μ : Law) :
    |μ.peak (v z.d) - rule (v z.d) (v z.c) (v z.e) μ.mean (μ.moment (v z.p))| ≤ v z.eHi := by
  let f := difference z.d z.p z.c z.e
  have he : μ.avg f = μ.peak (v z.d) - rule (v z.d) (v z.c) (v z.e) μ.mean (μ.moment (v z.p)) := by
    unfold f difference gap
    rw [Law.avg_sub,Law.avg_const,Law.avg_sub,Law.avg_scale,Law.avg_sub,Law.avg_sub,Law.avg_add,
      Law.avg_const,Law.avg_scale]
    change v z.c * (μ.moment (v z.p) - μ.mean) - (1 + (v z.d-1)*μ.mean -
      μ.peak (v z.d)) - v z.e = _
    unfold rule
    ring
  have hl := μ.avg_mono (f := fun _ => -(v z.eHi)) (g := f) (fun x hx => (abs_le.mp (enclosure h x hx)).1)
  have hu := μ.avg_mono (f := f) (g := fun _ => v z.eHi) (fun x hx => (abs_le.mp (enclosure h x hx)).2)
  rw [Law.avg_const,he] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

theorem interval (h : z.valid) {q c E : ℝ} (hb : Balanced (v z.d) q c E) :
    q ∈ Ioo (v z.pLo) (v z.pHi) ∧ E ∈ Icc (v z.eLo) (v z.eHi) := by
  have hU := uniform h
  obtain ⟨⟨d0,d1,p0,p1,_,_,a0,a1,b0,b1⟩,⟨_,o2,o3,o4,o5,o6,o7,_⟩,
    ⟨_,l1,_,_,t1,_,_,r1,_⟩,_,_,⟨g1,g2,g3,g4⟩⟩ := h
  have hd := unit d0 d1
  have hp := unit p0 p1
  have hl := point_mem l1.1
  have ht := point_mem t1.1
  have hr := point_mem r1.1
  have hlt := point_anti ((o4.trans o3).trans o2)
  have htr := point_anti ((o7.trans o6).trans o5)
  have hhi : E ≤ v z.eHi := by
    obtain ⟨M,hM,_,hm⟩ := separated hd hb hp
    exact hM.trans (hm _ ⟨rule (v z.d) (v z.c) (v z.e),fun μ _ => hU μ⟩)
  have hlo := three_site_bound hd hb hp hl ht hr hlt htr
  have hmid := lt_min (test_sound hd hp l1 t1 g1) (test_sound hd hp r1 t1 g2)
  have hq := localize hd hb (unit a0 a1) (unit b0 b1) hl ht hr hlt htr hhi
    (test_sound hd (unit a0 a1) l1 t1 g3) (test_sound hd (unit b0 b1) r1 t1 g4)
  exact ⟨hq,by linarith only [hmid,hlo],hhi⟩

def Certified (z : Row) : Prop :=
  v z.d ∈ OpenUnit ∧ v z.p ∈ OpenUnit ∧
  (∀ μ : Law, |μ.peak (v z.d) - rule (v z.d) (v z.c) (v z.e) μ.mean (μ.moment (v z.p))| ≤ v z.eHi) ∧
  ∃ q ∈ Ioo (v z.pLo) (v z.pHi), q ∈ OpenUnit ∧ risk (v z.d) q ∈ Icc (v z.eLo) (v z.eHi) ∧
    ∀ p ∈ OpenUnit, p ≠ q → risk (v z.d) q < risk (v z.d) p

theorem sound (h : z.valid) : z.Certified := by
  have hd := unit h.1.1 h.1.2.1
  have hp := unit h.1.2.2.1 h.1.2.2.2.1
  obtain ⟨q,c,E,hB⟩ := balanced_exists hd
  have hi := interval h hB
  obtain ⟨_,he,hs⟩ := sharp hd hB
  refine ⟨hd,hp,uniform h,q,hi.1,⟨hB.time.1,hB.time.2.trans hd.2⟩,?_,?_⟩
  · rw [he]
    exact hi.2
  · exact fun p hp hne => he.trans_lt (hs p hp hne)

end Row
end PulseThermal.Grid
