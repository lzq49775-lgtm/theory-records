import Bezier
import Ledger

/-! Exact affine dependence of material primitives on each aligned face. -/
namespace Diode.Cubic
noncomputable section
open Aux Set
deriving instance DecidableEq for Diode.Aux.Val

structure Vertex where
  x : ℤ
  y : ℤ
  z : Val
  deriving DecidableEq

def Vertex.pos (v : Vertex) : Pair := (v.x,v.y)

structure Arc where
  l : Vertex
  r : Vertex
  b : Val
  c : Val
  deriving DecidableEq

def Arc.atPoint (e : Arc) (t : ℝ) := line t e.l.pos e.r.pos
def Arc.paint (e : Arc) (t : ℝ) := bez3 t e.l.z.toPair e.b.toPair e.c.toPair e.r.z.toPair

structure Facet where
  A : Vertex
  B : Vertex
  C : Vertex
  ab₁ : Val
  ab₂ : Val
  ac₁ : Val
  ac₂ : Val
  bc₁ : Val
  bc₂ : Val
  mid : Val

def Facet.AB (f : Facet) : Arc := ⟨f.A,f.B,f.ab₁,f.ab₂⟩
def Facet.AC (f : Facet) : Arc := ⟨f.A,f.C,f.ac₁,f.ac₂⟩
def Facet.BC (f : Facet) : Arc := ⟨f.B,f.C,f.bc₁,f.bc₂⟩

def Facet.net (f : Facet) : Net :=
  ⟨f.A.z,f.ab₁,f.ac₁,f.ab₂,f.mid,f.ac₂,f.B.z,f.bc₁,f.bc₂,f.C.z⟩

def Facet.map (f : Facet) (p : Pair) := mix p f.A.pos f.B.pos f.C.pos
def Facet.zone (f : Facet) : Set Pair := f.map '' {p | simplex p}
def Painted (W : Field) (f : Facet) :=
  ∀ p, simplex p → W (f.map p).1 (f.map p).2 = f.net.bez p p p

theorem Facet.closed (f : Facet) : IsClosed f.zone := by
  have e : {p | simplex p} = (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩
      {p : Pair | p.1+p.2 ≤ 1} := by
    ext p
    constructor
    · intro h
      change simplex p at h
      unfold simplex at h
      exact ⟨⟨⟨h.1,by linarith⟩,⟨h.2.1,by linarith⟩⟩,h.2.2⟩
    · intro h
      exact ⟨h.1.1.1,h.1.2.1,h.2⟩
  have hc : IsCompact {p | simplex p} := by
    rw [e]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  have h : Continuous f.map := by
    unfold Facet.map mix
    exact (continuous_const.add (continuous_const.mul continuous_fst) |>.add
      (continuous_const.mul continuous_snd)).prodMk
      ((continuous_const.add (continuous_const.mul continuous_fst)).add
      (continuous_const.mul continuous_snd))
  exact (hc.image h).isClosed

def aligned (a x y z : ℤ) := decide ((x ≤ a ∧ y ≤ a ∧ z ≤ a) ∨ (a ≤ x ∧ a ≤ y ∧ a ≤ z))

def within (a d : ℤ) (f : Facet) :=
  aligned a f.A.x f.B.x f.C.x && aligned d f.A.x f.B.x f.C.x &&
  aligned a f.A.y f.B.y f.C.y && aligned d f.A.y f.B.y f.C.y

def lin (x y z : ℝ) (p : Pair) := x + (y-x)*p.1+(z-x)*p.2

variable {a d x y z : ℤ} {f : Facet} {p q : Pair}

private theorem hinge (h : aligned a x y z = true) (hp : simplex p) :
    Diode.hp a (lin x y z p) = lin (Diode.hp a x) (Diode.hp a y) (Diode.hp a z) p := by
  rcases of_decide_eq_true h with t|t
  · have hx : (x:ℝ) ≤ a := by exact_mod_cast t.1
    have hy : (y:ℝ) ≤ a := by exact_mod_cast t.2.1
    have hz : (z:ℝ) ≤ a := by exact_mod_cast t.2.2
    have ht : lin x y z p ≤ a := by
      unfold lin
      linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hp.2.2),
        mul_le_mul_of_nonneg_right hy hp.1,mul_le_mul_of_nonneg_right hz hp.2.1]
    rw [hp_low ht,hp_low hx,hp_low hy,hp_low hz]
    simp [lin]
  · have hx : (a:ℝ) ≤ x := by exact_mod_cast t.1
    have hy : (a:ℝ) ≤ y := by exact_mod_cast t.2.1
    have hz : (a:ℝ) ≤ z := by exact_mod_cast t.2.2
    have ht : (a:ℝ) ≤ lin x y z p := by
      unfold lin
      linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hp.2.2),
        mul_le_mul_of_nonneg_right hy hp.1,mul_le_mul_of_nonneg_right hz hp.2.1]
    rw [hp_high ht,hp_high hx,hp_high hy,hp_high hz]
    unfold lin
    ring

open Ledger (prim)

private theorem cast_prim (a d : ℤ) (m : Material) (x : ℤ) :
    (prim a d m x : ℝ) = law a d 63 m x := by
  cases m <;> simp only [prim,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_max,
    Int.cast_zero,law,ramp,hp] <;> push_cast <;> rfl

private theorem linearK (m : Material) (ha : aligned a x y z = true)
    (hd : aligned d x y z = true) (hp : simplex p) :
    law a d 63 m (lin x y z p) =
    lin (prim a d m x) (prim a d m y) (prim a d m z) p := by
  simp only [cast_prim]
  cases m with
  | A => rfl
  | B =>
    simp only [law,ramp,hinge ha hp,hinge hd hp]
    unfold lin
    ring
  | C =>
    simp only [law,hinge ha hp]
    unfold lin
    ring

private theorem deltaK (m : Material) (ha : aligned a x y z = true)
    (hd : aligned d x y z = true) (hp : simplex p) (hq : simplex q) :
    law a d 63 m (lin x y z q) - law a d 63 m (lin x y z p) =
    ((prim a d m y-prim a d m x : ℤ):ℝ)*(q.1-p.1)+
    ((prim a d m z-prim a d m x : ℤ):ℝ)*(q.2-p.2) := by
  rw [linearK m ha hd hp,linearK m ha hd hq]
  simp only [lin,Int.cast_sub]
  ring

def Facet.test (a d : ℤ) (f : Facet) (m : Material) :=
  let k := prim a d m
  f.net.check (k f.B.x-k f.A.x) (k f.B.y-k f.A.y) (k f.C.x-k f.A.x) (k f.C.y-k f.A.y)

def Facet.ok (a d : ℤ) (f : Facet) :=
  within a d f && f.test a d .A && f.test a d .B && f.test a d .C

theorem Facet.safe {W : Field} (good : f.ok a d = true) (pw : Painted W f) :
    TileSafe a d W f.zone := by
  simp only [Facet.ok,within,Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,t₁⟩,t₂⟩,t₃⟩ := good
  rintro m _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  have hc : f.test a d m = true := by cases m <;> assumption
  unfold sec
  rw [pw _ hu,pw _ hv]
  exact Net.secant hc hu hv (deltaK m h₁ h₂ hu hv) (deltaK m h₃ h₄ hu hv)

end
end Diode.Cubic

