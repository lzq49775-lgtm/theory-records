import PulseThermal.LocalDesign

/-! A lower bound from three interior sites. The trial parameters need
not solve the exact minimax system. -/
noncomputable section
open Set
namespace PulseThermal.Robust.Sites

variable {s : Sites} {e d p q c E a b u v : ℝ}

structure Minorant (s : Sites) (d p c E : ℝ) : Prop where
  duty : d ∈ OpenUnit
  time : p ∈ OpenUnit
  left : 2*E ≤ Timing.gap d p c s.l
  mid : Timing.gap d p c s.t ≤ 0
  right : 2*E ≤ Timing.gap d p c s.r

theorem Minorant.peak (z : s.Minorant d p c E) (he : e = 0 ∨ e = 1)
    (ha : a ∈ OpenUnit) (hb : b ∈ OpenUnit) :
    2*E + (d-1+c)*s.F e a b 1 - c*s.F e a b p ≤ s.D d e a b := by
  have h0 : Timing.gap d p c e = 0 := by
    rcases he with rfl|rfl
    · simp [Timing.gap,kernel_zero z.duty.1,Real.zero_rpow z.time.1.ne']
    · simp [Timing.gap]
  have hp : e^p = e := by
    rcases he with rfl|rfl
    · exact Real.zero_rpow z.time.1.ne'
    · exact Real.one_rpow _
  have eq := show s.D d e a b =
      blend a (Timing.gap d p c s.l) (Timing.gap d p c s.r) -
      blend b (Timing.gap d p c e) (Timing.gap d p c s.t) +
      (d-1+c)*s.F e a b 1 - c*s.F e a b p by
    simp only [Timing.gap,D,F,blend,hp,Real.rpow_one]
    ring
  have hx := blend_order (Ioo_subset_Icc_self ha) z.left z.right
  have hy := blend_order (Ioo_subset_Icc_self hb) h0.le z.mid
  rw [blend_self] at hx hy
  linarith only [hx,hy,eq]

theorem Minorant.front (z : s.Minorant d p c E) (he : e = 0 ∨ e = 1)
    (hv : 0 ≤ v) (hw : s.valid p e u v) :
    s.Front d v (E+c*u+(d-1+c)*v) e (s.A p e u v) (s.B p e u v) := by
  obtain ⟨hx,hy⟩ := s.shift z.time he u v
  refine ⟨hw.1,hw.2,?_,?_⟩
  · rw [hy,abs_of_nonneg (by linarith only [hv] : 0 ≤ 2*v)]
  · have hh := z.peak he hw.1 hw.2
    rw [hx,hy] at hh
    linarith only [hh]

theorem Minorant.third (z : s.Minorant d p c E) (hv : 0 ≤ v) (hw : s.valid p 0 (u+v) 0) :
    s.Front d v (E+c*u+(d-1+c)*v) 0 (s.A p 0 (u+v) 0) (s.B p 0 (u+v) 0) := by
  have h := z.front (Or.inl rfl) le_rfl hw
  refine ⟨h.aw,h.bw,h.terminal.trans (by linarith only [hv]),?_⟩
  linarith only [h.gap,mul_nonneg (sub_nonneg.mpr z.duty.2.le) hv]

theorem Minorant.lower (z : s.Minorant d p c E) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : s.Good p 1 u v) (hq : q ∈ OpenUnit) :
    E+c*u+(d-1+c)*v ≤ risk d q u v := by
  obtain ⟨hA,hB,hC,ha,hb⟩ := hw
  rw [one_mul] at hC
  obtain ⟨AX,AY⟩ := s.shift z.time (e := 0) (Or.inl rfl) u v
  obtain ⟨BX,BY⟩ := s.shift z.time (e := 1) (Or.inr rfl) u v
  obtain ⟨CX,CY⟩ := s.shift z.time (e := 0) (Or.inl rfl) (u+v) 0
  exact Tests.lower ⟨z.front (Or.inl rfl) hv hA,z.front (Or.inr rfl) hv hB,z.third hv hC,
    AX.ge,BX.ge,by linarith only [AX,hu],by linarith only [BX,hu],
    by linarith only [AX,AY,hu,hv],by linarith only [BX,BY,hu,hv],
    by linarith only [CX,hu,hv],by linarith only [CY],ha,hb⟩ z.duty z.time hu hq

end PulseThermal.Robust.Sites
