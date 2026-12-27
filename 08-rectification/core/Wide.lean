import AllBudgets

/-! A library with a relatively wide first band. Multiplying temperature
widths by four gives (23 n, 3, ..., 3). Both materials are one over the
first band, then alternate between 1/3 and 3 in opposite phases. -/
namespace Diode.Bands.Wide
noncomputable section
open Pattern
variable {n i : ℕ} (h : 0 < n) {x : ℝ}

def lib (n : ℕ) (hn : 0 < n) : Pattern := ⟨4/3,9/4,n,by norm_num,by norm_num,hn⟩

def normK (m : Bool) (x : ℝ) := (lib n h).table.K m x-(lib n h).table.K m 0

include h

theorem width : (lib n h).A=23/4*n := by simp only [lib,A];ring

theorem increment (i : ℕ) : (lib n h).start (i+1)-(lib n h).start i=3/4 := by
  unfold start
  push_cast
  simp only [lib,p]
  ring



theorem base (m : Bool) (l : 0 ≤ x) (r : x ≤ (lib n h).A) : normK h m x=x := by
  let s := lib n h
  have a : x ≤ s.table.T (0+1) := by rw [s.atOne];exact r
  have q := s.table.cell m (i:=0) s.table.pos s.table.zero.le (l.trans a)
    (s.table.zero.le.trans l) a
  change normK h m x=1*(x-0) at q
  rwa [one_mul,sub_zero] at q

theorem outer (m : Bool) (hi : i < n) :
    normK h m ((lib n h).start (i+1))-normK h m ((lib n h).start i)=
      (if m=bit (i+1) then (1:ℝ)/4 else 9/4) := by
  let s := lib n h
  have o := s.startInc (Nat.lt_succ_self i)
  have q : s.table.K m (s.start (i+1))-s.table.K m (s.start i)=
      s.table.k m (i+1)*(s.start (i+1)-s.start i) :=
    s.table.cell m (i:=i+1) (Nat.succ_lt_succ hi) le_rfl o.le o.le le_rfl
  have w : s.start (i+1)-s.start i=3/4 := increment h i
  rw [w] at q
  have a : s.table.k m (i+1)=if m=bit (i+1) then 1/3 else 3 := by
    simp only [s,lib,table,Nat.succ_ne_zero,if_false,amp]
    split <;> norm_num
  rw [a] at q
  unfold normK
  change s.table.K m _-s.table.K m 0-(s.table.K m _-s.table.K m 0)=_
  by_cases g : m=bit (i+1)
  · rw [if_pos g] at q ⊢
    linarith only [q]
  rw [if_neg g] at q ⊢
  linarith only [q]


theorem Kzero (m : Bool) : (lib n h).table.K m 0=0 := by
  let d := (lib n h).table
  have z : ∀ i : ℕ, lines d.T (d.k m) i 0=0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have x : 0 ≤ d.T i := d.zero.ge.trans (d.ordered.monotone (Nat.zero_le i))
      rw [lines,min_eq_left x,max_eq_right (sub_nonpos.mpr x),ih,mul_zero,add_zero]
  exact z _

theorem floor_at (hi : i ≤ n) :
    (lib n h).lower ((lib n h).start i)-(lib n h).lower 0=(lib n h).A+i*(1/4:ℝ) := by
  let s := lib n h
  induction i with
  | zero =>
    have z : s.start 0=s.A := by simp [start]
    have g : s.lower s.A-s.lower 0=s.A := s.centreProfile _ _
    change s.lower (s.start 0)-s.lower 0=s.A+(0:ℕ)*(1/4:ℝ)
    rw [z,g];norm_num
  | succ i ih =>
    have p := ih (by omega)
    have o := s.startInc (Nat.lt_succ_self i)
    have q : s.lower (s.start (i+1))-s.lower (s.start i)=
        (1/s.amp)*(s.start (i+1)-s.start i) :=
      linear s.table.ordered (fun j => if j=0 then 1 else 1/s.amp) (i:=i+1)
        (Nat.succ_lt_succ hi) le_rfl o.le o.le le_rfl
    have w : s.start (i+1)-s.start i=3/4 := increment h i
    rw [w,show s.amp=3 by norm_num [s,lib,amp]] at q
    unfold s at q
    push_cast
    linarith only [p,q]

def calibrated (n : ℕ) (hn : 0 < n) : Alternating where
  d := (lib n hn).table.medium
  n := n
  hn := hn
  A := (lib n hn).A
  l := 1/4
  D := 2
  lp := by norm_num
  dp := by norm_num
  wide := by
    rw [width hn]
    have nn : (0:ℝ)<n := by exact_mod_cast hn
    linarith only [nn]
  cut := (lib n hn).start
  inc := (lib n hn).startInc
  start := by simp [Pattern.start]
  finish := (lib n hn).endStart
  common := by
    intro m y a b
    have g := base hn m a b
    rw [normK,Kzero hn,sub_zero] at g
    exact g
  step := by
    intro m i hi
    have g := outer hn m hi
    rw [normK,normK,sub_sub_sub_cancel_right] at g
    rw [show (1:ℝ)/4+2=9/4 by norm_num]
    exact g
  floorK := fun x => (lib n hn).lower x-(lib n hn).lower 0
  mono := fun _ _ p => sub_le_sub_right ((lib n hn).lower.monotone p) _
  zero := sub_self _
  atCut := fun _ hi => floor_at hn hi
  below := by
    intro m x y a b c
    rw [sub_sub_sub_cancel_right]
    exact ((lib n hn).controls m a b c).2

end
end Diode.Bands.Wide

