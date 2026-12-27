import SweepGeometry

/-! The moving boundary need only describe each vertical section.
Above and below are interpreted after the fixed shear. -/
namespace Diode.Cubic
noncomputable section
open Aux Set

structure Guard (N : ℤ) (W : Field) (R : Set Pair) (z c : Pair) : Prop where
  bound : ∀ p ∈ R, πx p = πx z → p.2 ≤ z.2
  color : z ∈ R → W z.1 z.2 = c
  fill : ∀ p ∈ square N, πx p = πx z → p.2 < z.2 → p ∈ R

def Rim (N : ℤ) (W : Field) (R : Set Pair) (e : Arc) :=
  ∀ s ∈ Icc (0:ℝ) 1, Guard N W R (e.atPoint s) (e.paint s)

def Side (N : ℤ) (W : Field) (R : Set Pair) (f : Facet) (kind : Pair → Prop) :=
  ∀ p, kind p → Guard N W R (f.map p) (f.net.bez p p p)

variable {N a d : ℤ} {W Z : Field} {R : Set Pair} {f : Facet} {p q : Pair}

theorem base_iff : Side N W R f base ↔ Rim N W R f.AC := by
  constructor
  · intro h s hs
    have t := h (0,s) ⟨⟨le_rfl,hs.1,by simpa using hs.2⟩,rfl⟩
    rw [Net.edgeAC,Facet.map,mix_ac] at t
    exact t
  · intro h z hz
    rcases z with ⟨x,y⟩
    obtain ⟨⟨_,h₁,h₂⟩,hx⟩ := hz
    change x = 0 at hx
    subst x
    rw [Net.edgeAC,Facet.map,mix_ac]
    exact h y ⟨h₁,by simpa using h₂⟩

theorem fork_iff : Side N W R f fork ↔ Rim N W R f.AB ∧ Rim N W R f.BC := by
  constructor
  · intro h
    constructor
    · intro s hs
      have t := h (s,0) ⟨⟨hs.1,le_rfl,by simpa using hs.2⟩,Or.inl rfl⟩
      rw [Net.edgeAB,Facet.map,mix_ab] at t
      exact t
    · intro s hs
      have t := h (1-s,s) ⟨⟨sub_nonneg.mpr hs.2,hs.1,by dsimp;linarith⟩,
        Or.inr (by dsimp;ring)⟩
      rw [Net.edgeBC,Facet.map,mix_bc] at t
      exact t
  · intro h z hz
    rcases z with ⟨x,y⟩
    obtain ⟨⟨h₁,h₂,h₃⟩,hf⟩ := hz
    dsimp only at h₁ h₂ h₃ hf
    rcases hf with t|t
    · subst y
      rw [Net.edgeAB,Facet.map,mix_ab]
      exact h.1 x ⟨h₁,by linarith⟩
    · have e : x = 1-y := by linarith
      rw [e,Net.edgeBC,Facet.map,mix_bc]
      exact h.2 y ⟨h₂,by linarith⟩

structure Layer (f : Facet) (low high : Pair → Prop) : Prop where
  lo : ∀ p, low p → simplex p
  hi : ∀ p, high p → simplex p
  locate : ∀ p, simplex p → ∃ q, low q ∧ πx (f.map q) = πx (f.map p)
  lower : ∀ p q, low p → simplex q → πx (f.map p) = πx (f.map q) →
    (f.map p).2 ≤ (f.map q).2
  upper : ∀ p q, high p → simplex q → πx (f.map p) = πx (f.map q) →
    (f.map q).2 ≤ (f.map p).2

theorem Sweepable.rise (h : Sweepable f) (t : (0:ℝ) < f.det) : Layer f base fork := by
  refine ⟨fun _ h => h.1,fun _ h => h.1,?_,?_,?_⟩
  · intro p hp
    exact h.base_at (h.shadow hp).1 (h.shadow hp).2
  · intro p q hp hq e
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h.ac)
    rw [vertical e.symm,hp.2,sub_zero]
    exact mul_nonneg t.le hq.1
  · intro p q hp hq e
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h.ac)
    rw [vertical e]
    exact mul_nonneg t.le (sub_nonneg.mpr (h.fork_max hq hp e.symm))

theorem Sweepable.fall (h : Sweepable f) (t : (f.det:ℝ) < 0) : Layer f fork base := by
  refine ⟨fun _ h => h.1,fun _ h => h.1,?_,?_,?_⟩
  · intro p hp
    exact h.fork_at (h.shadow hp).1 (h.shadow hp).2
  · intro p q hp hq e
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h.ac)
    rw [vertical e.symm]
    exact mul_nonneg_of_nonpos_of_nonpos t.le (sub_nonpos.mpr (h.fork_max hq hp e.symm))
  · intro p q hp hq e
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h.ac)
    rw [vertical e,hp.2]
    exact mul_nonneg_of_nonpos_of_nonpos t.le (sub_nonpos.mpr hq.1)

variable {low high : Pair → Prop}

theorem Layer.extend (h : Layer f low high) (s : Sweepable f) (side : Side N W R f low)
    (tiled : Tiled a d W R) (good : f.ok a d = true) :
    ∃ Z : Field, Tiled a d Z (R ∪ f.zone) ∧ Painted Z f ∧
      (∀ z ∈ R, Z z.1 z.2 = W z.1 z.2) ∧ Side N Z (R ∪ f.zone) f high := by
  classical
  obtain ⟨F,hF⟩ := s.paint
  let Z := fun x y => if (x,y) ∈ f.zone then F x y else W x y
  have painted : Painted Z f := by
    intro p hp
    have mem : f.map p ∈ f.zone := ⟨p,hp,rfl⟩
    simp only [Z,Prod.mk.eta,if_pos mem,hF _ hp]
  have keep : ∀ z ∈ R, Z z.1 z.2 = W z.1 z.2 := by
    intro z hz
    by_cases hm : z ∈ f.zone
    · obtain ⟨p,hp,rfl⟩ := hm
      obtain ⟨q,hq,eq⟩ := h.locate p hp
      have ee := le_antisymm (h.lower q p hq hp eq) ((side q hq).bound _ hz eq.symm)
      have z := point_eq eq ee
      have v := (side q hq).color (by rw [z]; exact hz)
      rw [← z,painted q (h.lo q hq),v]
    · simp only [Z,Prod.mk.eta,if_neg hm]
  refine ⟨Z,Tiled.put (tiled.congr keep) f.closed (Facet.safe good painted),painted,keep,?_⟩
  intro p hp
  have sp := h.hi p hp
  obtain ⟨q,hq,eq⟩ := h.locate p sp
  refine ⟨?_,fun _ => painted p sp,?_⟩
  · rintro z (hz|⟨w,hw,rfl⟩) he
    · exact ((side q hq).bound z hz (he.trans eq.symm)).trans (h.lower _ _ hq sp eq)
    · exact h.upper p w hp hw he.symm
  · intro z hz he hy
    have g := eq.trans he.symm
    rcases lt_or_ge z.2 (f.map q).2 with t|t
    · exact Or.inl ((side q hq).fill z hz g.symm t)
    · exact Or.inr (between (h.lo q hq) sp g he.symm t hy.le)

end
end Diode.Cubic

