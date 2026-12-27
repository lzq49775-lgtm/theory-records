import HeatSplit

/-!
AMTD price test. All lists, including price lists, have the final stage at the head.
X = -w t', Y = -w (w t)'', Z = -w V''.  The independently selectable positive
quantity a = r (1-r/2) D absorbs the inlet gap. This gives a polynomial update,
including on the algebraic boundary used in the necessity proof.
-/
noncomputable section
namespace AMTD

structure Input where
  r : ℝ
  a : ℝ
  p : ℝ

def Input.Valid (i : Input) : Prop := 0 < i.r ∧ i.r < 1 ∧ 0 < i.a

structure Jet where
  X : ℝ
  Y : ℝ
  Z : ℝ

def advance (i : Input) (u : Jet) : Jet :=
  let y := (1-i.r)*u.Y + i.r*(2-i.r)*u.X + i.r*i.a
  ⟨(1-i.r)*u.X+i.a, y, u.Z+i.p*(y-u.Y)⟩

def jets : List Input → Jet
  | [] => ⟨0,0,0⟩
  | i :: l => advance i (jets l)

/-- The threshold imposed on the next price. Called only for ≥ 2 stages
in the definition of Allowed. The singleton convention serves the lower bound. -/
def cap : List ℝ → ℝ
  | [] => 0
  | [p,q] => min p q
  | p :: _ => p

/-- Prices are unrestricted for length 1 or 2. With stages in flow order,
min(p₁,p₂) ≥ p₃ ≥ ... ≥ pₙ. Positivity is a separate hypothesis. -/
def Allowed : List ℝ → Prop
  | [] => True
  | p :: l => Allowed l ∧ (2 ≤ l.length → p ≤ cap l)

def Positive (ps : List ℝ) : Prop := ∀ p ∈ ps, 0 < p

theorem cap_pos {ps : List ℝ} (hp : Positive ps) (hne : ps ≠ []) :
    0 < cap ps := by
  match ps with
  | [] => exact (hne rfl).elim
  | [p] => exact hp p (by simp)
  | [p,q] => exact lt_min (hp p (by simp)) (hp q (by simp))
  | p :: _ :: _ :: _ => exact hp p (by simp)

theorem positive_xy {l : List Input} (hl : ∀ i ∈ l, i.Valid) (hne : l ≠ []) :
    0 < (jets l).X ∧ 0 < (jets l).Y := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons i l ih =>
    obtain ⟨⟨hr,hb,ha⟩,hl'⟩ := List.forall_mem_cons.mp hl
    have base : 0 ≤ (jets l).X ∧ 0 ≤ (jets l).Y := by
      by_cases he : l = []
      · simp [he,jets]
      · exact ⟨(ih hl' he).1.le,(ih hl' he).2.le⟩
    have hd : 0 < 1 - i.r := sub_pos.mpr hb
    have hd' : 0 < 2 - i.r := by linarith only [hb]
    obtain ⟨hx,hy⟩ := base
    simp only [jets, advance]
    constructor <;> positivity

/-- This strict sign is special to the second stage. -/
theorem second_increment {i j : Input} (hi : i.Valid) (hj : j.Valid) :
    0 < (jets [j,i]).Y - (jets [i]).Y := by
  have he : (jets [j,i]).Y - (jets [i]).Y =
      j.r * (2 - j.r - i.r) * i.a + j.r*j.a := by
    simp only [jets,advance]
    ring
  obtain ⟨_,hi',ha⟩ := hi
  obtain ⟨hr,hj',hb⟩ := hj
  have hd : 0 < 2 - j.r - i.r := by linarith
  rw [he]
  positivity

/-- Sharp lower estimate used in the induction. No sign restriction on prices. -/
theorem cap_bound {l : List Input} (hl : ∀ i ∈ l, i.Valid)
    (ho : Allowed (l.map Input.p)) :
    cap (l.map Input.p) * (jets l).Y ≤ (jets l).Z := by
  induction l with
  | nil => simp [jets,cap]
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.forall_mem_cons.mp hl
    rw [List.map_cons,Allowed] at ho
    rw [List.map_cons]
    match l with
    | [] => simp [cap,jets,advance]
    | [j] =>
      have h₁ := mul_le_mul_of_nonneg_right (min_le_right i.p j.p)
        (positive_xy hl' (by simp)).2.le
      have h₂ := mul_le_mul_of_nonneg_right (min_le_left i.p j.p)
        (second_increment (hl' j (by simp)) hi).le
      have he : (jets [i,j]).Z = j.p * (jets [j]).Y +
          i.p * ((jets [i,j]).Y - (jets [j]).Y) := by simp [jets,advance]
      rw [he]
      simp only [List.map_cons,List.map_nil,cap]
      linarith only [h₁,h₂]
    | j :: k :: t =>
      have bound := ih hl' ho.1
      have h₁ := mul_le_mul_of_nonneg_right (ho.2 (by simp)) (positive_xy hl' (by simp)).2.le
      have he : (jets (i::j::k::t)).Z = (jets (j::k::t)).Z +
          i.p * ((jets (i::j::k::t)).Y - (jets (j::k::t)).Y) := rfl
      rw [he]
      change i.p * (jets (i :: j :: k :: t)).Y ≤ _
      linarith only [bound,h₁]

theorem price_positive {l : List Input} (hl : ∀ i ∈ l, i.Valid) (hn : l ≠ [])
    (hp : Positive (l.map Input.p)) (ho : Allowed (l.map Input.p)) :
    0 < (jets l).Z :=
  lt_of_lt_of_le (mul_pos (cap_pos hp (by simpa)) (positive_xy hl hn).2) (cap_bound hl ho)

end AMTD
