import PulseThermal.ProfileOrder

/-! The two intersecting chords continue to intersect after a small shift
of the observation pair. The shift is given explicitly by Cramer's rule. -/
noncomputable section
open Set
namespace PulseThermal.Robust.Sites
variable (s : Sites) {e p u v a b : ℝ}

def det (p e : ℝ) :=
  (s.r-s.l)*(s.t^p-e) - (s.r^p-s.l^p)*(s.t-e)

def A (p e u v : ℝ) :=
  ((2*v-s.l+e)*(s.t^p-e) - (-2*u-s.l^p+e)*(s.t-e)) / s.det p e

def B (p e u v : ℝ) :=
  ((2*v-s.l+e)*(s.r^p-s.l^p) - (-2*u-s.l^p+e)*(s.r-s.l)) / s.det p e

theorem cross (hp : p ∈ OpenUnit) (he : e = 0 ∨ e = 1) :
    ∃ a ∈ OpenUnit, ∃ b ∈ OpenUnit, s.F e a b p = 0 ∧ s.F e a b 1 = 0 := by
  rcases he with rfl|rfl
  · obtain ⟨b,hb,a,ha,hm,hn⟩ := Sampling.intersect hp le_rfl s.hl s.lt s.tr s.hr.le
    rw [Real.zero_rpow hp.1.ne'] at hn
    refine ⟨a,ha,b,hb,sub_eq_zero.mpr hn.symm,?_⟩
    simpa only [F,Real.rpow_one,sub_eq_zero] using hm.symm
  · obtain ⟨a,ha,b,hb,hm,hn⟩ := Sampling.intersect hp s.hl.le s.lt s.tr s.hr le_rfl
    rw [Real.one_rpow] at hn
    refine ⟨a,ha,1-b,⟨sub_pos.mpr hb.2,by linarith only [hb.1]⟩,?_,?_⟩
    · rw [F,hn]
      unfold blend
      ring
    · simp only [F,Real.rpow_one,hm]
      unfold blend
      ring

theorem det_pos (hp : p ∈ OpenUnit) (he : e = 0 ∨ e = 1) : 0 < s.det p e := by
  obtain ⟨a,_,b,hb,hp',h1⟩ := s.cross hp he
  have h := sec_power hp s.hl.le s.lt s.tr s.hr.le
  unfold sec at h
  rw [div_lt_div_iff₀ (sub_pos.mpr s.tr) (sub_pos.mpr s.lt)] at h
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr hb.2.le)
  have heq : (1-b)*s.det p e =
      (s.t^p-s.l^p)*(s.r-s.t)-(s.r^p-s.t^p)*(s.t-s.l) := by
    simp only [F,blend,Real.rpow_one] at hp' h1
    unfold det
    linear_combination (s.r-s.l)*hp' - (s.r^p-s.l^p)*h1
  rw [heq]
  exact sub_pos.mpr h

theorem shift (hp : p ∈ OpenUnit) (he : e = 0 ∨ e = 1) (u v : ℝ) :
    s.F e (s.A p e u v) (s.B p e u v) p = -2*u ∧
    s.F e (s.A p e u v) (s.B p e u v) 1 = 2*v := by
  have hd := (s.det_pos hp he).ne'
  simp only [F,A,B,blend,Real.rpow_one]
  constructor <;> field_simp <;> unfold det <;> ring

theorem weights_zero (hp : p ∈ OpenUnit) (he : e = 0 ∨ e = 1) :
    s.A p e 0 0 ∈ OpenUnit ∧ s.B p e 0 0 ∈ OpenUnit := by
  obtain ⟨a,ha,b,hb,hp',h1⟩ := s.cross hp he
  simp only [F,blend,Real.rpow_one] at hp' h1
  have hd := (s.det_pos hp he).ne'
  have hA : s.A p e 0 0 = a := by
    rw [A,div_eq_iff hd]
    unfold det
    linear_combination (s.t-e)*hp' - (s.t^p-e)*h1
  have hB : s.B p e 0 0 = b := by
    rw [B,div_eq_iff hd]
    unfold det
    linear_combination (s.r-s.l)*hp' - (s.r^p-s.l^p)*h1
  rw [hA,hB]
  exact ⟨ha,hb⟩

theorem A_cont {α : Type*} [TopologicalSpace α] (p e : ℝ) {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun z => s.A p e (u z) (v z)) := by
  unfold A
  fun_prop

theorem B_cont {α : Type*} [TopologicalSpace α] (p e : ℝ) {u v : α → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun z => s.B p e (u z) (v z)) := by
  unfold B
  fun_prop

end PulseThermal.Robust.Sites
