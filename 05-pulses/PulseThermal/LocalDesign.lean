import PulseThermal.Shift
import PulseThermal.ProfileTrial

/-! A sufficient open condition for the noiseless optimal sampling time
to remain optimal. The early and terminal tolerances may be different. -/
noncomputable section
open Set Filter
open scoped Topology
namespace PulseThermal.Robust.Sites

variable (s : Sites) {p c d E u v e a b h : ℝ}

def valid (p e u v : ℝ) :=
  s.A p e u v ∈ OpenUnit ∧ s.B p e u v ∈ OpenUnit

def slope (p e u v : ℝ) := s.G (s.A p e u v) (s.B p e u v) p

def Good (p h u v : ℝ) : Prop :=
  s.valid p 0 u v ∧ s.valid p 1 u v ∧ s.valid p 0 (u+h*v) 0 ∧
  s.slope p 0 u v < 0 ∧ 0 < s.slope p 1 u v

theorem slope_cont {α : Type*} [TopologicalSpace α] (p e : ℝ) {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun z => s.slope p e (u z) (v z)) := by
  have hA := s.A_cont p e hu hv
  have hB := s.B_cont p e hu hv
  unfold slope G blend
  fun_prop

theorem valid_open {α : Type*} [TopologicalSpace α] (p e : ℝ) {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) : IsOpen {z | s.valid p e (u z) (v z)} :=
  (isOpen_Ioo.preimage (s.A_cont p e hu hv)).inter (isOpen_Ioo.preimage (s.B_cont p e hu hv))

theorem good_open (p h : ℝ) : IsOpen {z : ℝ × ℝ | s.Good p h z.1 z.2} := by
  have X : Continuous (fun z : ℝ × ℝ => z.1) := continuous_fst
  have Y : Continuous (fun z : ℝ × ℝ => z.2) := continuous_snd
  exact (s.valid_open p 0 X Y).inter ((s.valid_open p 1 X Y).inter
    ((s.valid_open p 0 (X.add (continuous_const.mul Y)) continuous_const).inter
      ((isOpen_lt (s.slope_cont p 0 X Y) continuous_const).inter
        (isOpen_lt continuous_const (s.slope_cont p 1 X Y)))))

theorem good_zero (hp : p ∈ OpenUnit) (h : ℝ) : s.Good p h 0 0 := by
  have hA := s.weights_zero hp (e := 0) (Or.inl rfl)
  have hB := s.weights_zero hp (e := 1) (Or.inr rfl)
  have he := s.shift hp (e := 0) (Or.inl rfl) 0 0
  have hf := s.shift hp (e := 1) (Or.inr rfl) 0 0
  simp only [mul_zero] at he hf
  exact ⟨hA,hB,by rw [mul_zero,add_zero]; exact hA,
    negative_at_match hA.1 hp.2 he.1 he.2,positive_at_match hB.1 hp hf.1 hf.2⟩

theorem small (hp : p ∈ OpenUnit) (h : ℝ) :
    ∃ δ > 0, ∀ u ∈ Ico 0 δ, ∀ v ∈ Ico 0 δ, s.Good p h u v := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp
    ((s.good_open p h).mem_nhds (x := ((0:ℝ),(0:ℝ))) (s.good_zero hp h))
  refine ⟨δ,hδ,fun u hu v hv => hh (show (u,v) ∈ Metric.ball ((0:ℝ),(0:ℝ)) δ from ?_)⟩
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
    abs_of_nonneg hu.1,abs_of_nonneg hv.1]
  exact max_lt hu.2 hv.2

structure Contacts (s : Sites) (d p c E : ℝ) : Prop where
  duty : d ∈ OpenUnit
  design : Timing.Balanced d p c E
  left : Timing.gap d p c s.l = 2*E
  mid : Timing.gap d p c s.t = 0
  right : Timing.gap d p c s.r = 2*E

variable {s}

theorem Contacts.time (z : s.Contacts d p c E) : p ∈ OpenUnit :=
  ⟨z.design.time.1,z.design.time.2.trans z.duty.2⟩

theorem Contacts.price (z : s.Contacts d p c E) : 0 < (d-1+c)/c :=
  div_pos (Timing.coefficient_sign z.duty z.design) z.design.coeff.1

theorem Contacts.peak (z : s.Contacts d p c E) (he : e = 0 ∨ e = 1) (a b : ℝ) :
    s.D d e a b = 2*E + (d-1+c)*s.F e a b 1 - c*s.F e a b p := by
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
  simpa only [z.left,z.mid,z.right,h0,blend_self,sub_zero] using eq

theorem Contacts.front (z : s.Contacts d p c E) (he : e = 0 ∨ e = 1)
    (hv : 0 ≤ v) (hw : s.valid p e u v) :
    s.Front d v (E+c*u+(d-1+c)*v) e (s.A p e u v) (s.B p e u v) := by
  obtain ⟨hx,hy⟩ := s.shift z.time he u v
  refine ⟨hw.1,hw.2,?_,?_⟩
  · rw [hy,abs_of_nonneg (by linarith only [hv] : 0 ≤ 2*v)]
  · rw [z.peak he,hx,hy]
    exact le_of_eq (by ring)

theorem Contacts.third (z : s.Contacts d p c E) (hv : 0 ≤ v)
    (hw : s.valid p 0 (u+((d-1+c)/c)*v) 0) :
    s.Front d v (E+c*u+(d-1+c)*v) 0
      (s.A p 0 (u+((d-1+c)/c)*v) 0) (s.B p 0 (u+((d-1+c)/c)*v) 0) := by
  have h := z.front (Or.inl rfl) le_rfl hw
  have hc := z.design.coeff.1.ne'
  have he : E+c*(u+((d-1+c)/c)*v)+(d-1+c)*0 = E+c*u+(d-1+c)*v := by
    field_simp
    ring
  rw [he] at h
  exact ⟨h.aw,h.bw,h.terminal.trans (by linarith only [hv]),h.gap⟩

theorem Contacts.tests (z : s.Contacts d p c E) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : s.Good p ((d-1+c)/c) u v) :
    s.Tests d p u v (E+c*u+(d-1+c)*v) (s.A p 0 u v) (s.B p 0 u v)
      (s.A p 1 u v) (s.B p 1 u v)
      (s.A p 0 (u+((d-1+c)/c)*v) 0) (s.B p 0 (u+((d-1+c)/c)*v) 0) := by
  obtain ⟨hA,hB,hC,ha,hb⟩ := hw
  obtain ⟨AX,AY⟩ := s.shift z.time (e := 0) (Or.inl rfl) u v
  obtain ⟨BX,BY⟩ := s.shift z.time (e := 1) (Or.inr rfl) u v
  obtain ⟨CX,CY⟩ := s.shift z.time (e := 0) (Or.inl rfl) (u+((d-1+c)/c)*v) 0
  have hc := mul_nonneg z.price.le hv
  refine ⟨z.front (Or.inl rfl) hv hA,z.front (Or.inr rfl) hv hB,z.third hv hC,
    AX.ge,BX.ge,?_,?_,?_,?_,?_,?_,ha,hb⟩
  all_goals linarith only [AX,AY,BX,BY,CX,CY,hu,hv,hc]

end PulseThermal.Robust.Sites
