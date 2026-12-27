import Tiles
import GridCell

/-! Cubic Bernstein patches via a symmetric, multi-affine blossom. The
difference along a secant is telescoped one argument at a time. This
avoids differentiating any piecewise-defined field. -/
namespace Diode.Cubic
noncomputable section
open Aux Set

def simplex (p : Pair) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1

def mix (p A B C : Pair) : Pair :=
  (A.1+(B.1-A.1)*p.1+(C.1-A.1)*p.2, A.2+(B.2-A.2)*p.1+(C.2-A.2)*p.2)

def line (s : ℝ) (A B : Pair) : Pair := blend A B s

def bez2 (s : ℝ) (A B C : Pair) := line s (line s A B) (line s B C)
def bez3 (s : ℝ) (A B C D : Pair) := line s (bez2 s A B C) (bez2 s B C D)

theorem bez_first (A B C D : Pair) : bez3 0 A B C D = A := by
  simp [bez3,bez2,line,blend]

theorem bez_last (A B C D : Pair) : bez3 1 A B C D = D := by
  apply Prod.ext <;> simp [bez3,bez2,line,blend]

theorem mix_ab (s : ℝ) (A B C : Pair) : mix (s,0) A B C = line s A B := by
  simp [mix,line,blend]

theorem mix_ac (s : ℝ) (A B C : Pair) : mix (0,s) A B C = line s A C := by
  simp [mix,line,blend]

theorem mix_bc (s : ℝ) (A B C : Pair) : mix (1-s,s) A B C = line s B C := by
  apply Prod.ext <;> simp [mix,line,blend] <;> ring

def quad (p q A B C D E F : Pair) :=
  mix p (mix q A B C) (mix q B D E) (mix q C E F)

private theorem swap2 (p q A B C D E F : Pair) :
    quad p q A B C D E F = quad q p A B C D E F := by
  apply Prod.ext <;> simp only [quad,mix] <;> ring

structure Net where
  aaa : Val
  aab : Val
  aac : Val
  abb : Val
  abc : Val
  acc : Val
  bbb : Val
  bbc : Val
  bcc : Val
  ccc : Val

def Net.bez (T : Net) (p q r : Pair) :=
  mix p
    (quad q r T.aaa.toPair T.aab.toPair T.aac.toPair T.abb.toPair T.abc.toPair T.acc.toPair)
    (quad q r T.aab.toPair T.abb.toPair T.abc.toPair T.bbb.toPair T.bbc.toPair T.bcc.toPair)
    (quad q r T.aac.toPair T.abc.toPair T.acc.toPair T.bbc.toPair T.bcc.toPair T.ccc.toPair)

theorem Net.swap23 (T : Net) (p q r : Pair) : T.bez p q r = T.bez p r q := by
  unfold Net.bez
  rw [swap2 q r,swap2 q r,swap2 q r]

theorem Net.swap12 (T : Net) (p q r : Pair) : T.bez p q r = T.bez q p r := by
  exact swap2 p q
    (mix r T.aaa.toPair T.aab.toPair T.aac.toPair)
    (mix r T.aab.toPair T.abb.toPair T.abc.toPair)
    (mix r T.aac.toPair T.abc.toPair T.acc.toPair)
    (mix r T.abb.toPair T.bbb.toPair T.bbc.toPair)
    (mix r T.abc.toPair T.bbc.toPair T.bcc.toPair)
    (mix r T.acc.toPair T.bcc.toPair T.ccc.toPair)

theorem Net.edgeAB (T : Net) (s : ℝ) : T.bez (s,0) (s,0) (s,0) =
    bez3 s T.aaa.toPair T.aab.toPair T.abb.toPair T.bbb.toPair := by
  simp only [Net.bez,quad,mix_ab,bez3,bez2]

theorem Net.edgeAC (T : Net) (s : ℝ) : T.bez (0,s) (0,s) (0,s) =
    bez3 s T.aaa.toPair T.aac.toPair T.acc.toPair T.ccc.toPair := by
  simp only [Net.bez,quad,mix_ac,bez3,bez2]

theorem Net.edgeBC (T : Net) (s : ℝ) : T.bez (1-s,s) (1-s,s) (1-s,s) =
    bez3 s T.bbb.toPair T.bbc.toPair T.bcc.toPair T.ccc.toPair := by
  simp only [Net.bez,quad,mix_bc,bez3,bez2]

def Opp (x y : ℝ) (P Q : Pair) := x*(Q.1-P.1)+y*(Q.2-P.2) ≤ 0

variable {x y : ℝ} {p q A B C D E F : Pair}

theorem Opp.trans (u : Opp x y A B) (v : Opp x y B C) : Opp x y A C := by
  unfold Opp at *
  linarith only [u,v]

theorem Opp.mix (h : simplex p) (a : Opp x y A D) (b : Opp x y B E)
    (c : Opp x y C F) : Opp x y (mix p A B C) (mix p D E F) := by
  simp only [Opp,Diode.Cubic.mix] at a b c ⊢
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2.2) a,
    mul_nonpos_of_nonneg_of_nonpos h.1 b, mul_nonpos_of_nonneg_of_nonpos h.2.1 c]

/-- Integer quadratic-form check, expressed in the two edge directions. -/
def check3 (i j k l : ℤ) (A B C : Val) :=
  let a := i*(B.f-A.f)+j*(B.g-A.g)
  let b := i*(C.f-A.f)+j*(C.g-A.g)+k*(B.f-A.f)+l*(B.g-A.g)
  let c := k*(C.f-A.f)+l*(C.g-A.g)
  decide (a ≤ 0 ∧ c ≤ 0 ∧ b*b ≤ 4*a*c)

def Net.check (T : Net) (i j k l : ℤ) :=
  check3 i j k l T.aaa T.aab T.aac && check3 i j k l T.aab T.abb T.abc &&
  check3 i j k l T.aac T.abc T.acc && check3 i j k l T.abb T.bbb T.bbc &&
  check3 i j k l T.abc T.bbc T.bcc && check3 i j k l T.acc T.bcc T.ccc

variable {i j k l : ℤ} {T : Net}

theorem check3_sound {A B C : Val} (h : check3 i j k l A B C = true)
    (hx : x = i*(q.1-p.1)+k*(q.2-p.2)) (hy : y = j*(q.1-p.1)+l*(q.2-p.2)) :
    Opp x y (mix p A.toPair B.toPair C.toPair) (mix q A.toPair B.toPair C.toPair) := by
  unfold check3 at h
  dsimp only at h
  have hh := of_decide_eq_true h
  have hc : cone
      (i*((B.f:ℝ)-A.f)+j*((B.g:ℝ)-A.g))
      (i*((C.f:ℝ)-A.f)+j*((C.g:ℝ)-A.g)+k*((B.f:ℝ)-A.f)+l*((B.g:ℝ)-A.g))
      (k*((C.f:ℝ)-A.f)+l*((C.g:ℝ)-A.g)) := by
    unfold cone
    rw [pow_two]
    exact_mod_cast hh
  simp only [Opp,mix,Val.toPair,hx,hy]
  linarith only [quadratic hc (q.1-p.1) (q.2-p.2)]

theorem Net.secant (h : T.check i j k l = true) (hp : simplex p) (hq : simplex q)
    (hx : x = i*(q.1-p.1)+k*(q.2-p.2)) (hy : y = j*(q.1-p.1)+l*(q.2-p.2)) :
    Opp x y (T.bez p p p) (T.bez q q q) := by
  simp only [Net.check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  have step {a b : Pair} (ha : simplex a) (hb : simplex b) :
      Opp x y (T.bez a b p) (T.bez a b q) := by
    unfold Net.bez quad
    apply Opp.mix ha <;> apply Opp.mix hb <;> apply check3_sound _ hx hy <;> assumption
  have t := step hq hq
  rw [T.swap23 q q p,T.swap12 q p q] at t
  have v := step hp hp
  have b := step hp hq
  rw [T.swap23 p q p] at b
  exact v.trans (b.trans t)

end
end Diode.Cubic

