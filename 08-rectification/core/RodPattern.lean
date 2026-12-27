import Markers

/-!
Parameters for alternating two-law examples. The target R and the
additional factor c are arbitrary numbers greater than one. Each row
takes values between 1/(R*c) and R*c.
-/
namespace Diode.Bands
noncomputable section

structure Pattern where
  R : ℝ
  c : ℝ
  n : ℕ
  ht : 1 < R
  hc : 1 < c
  hn : 0 < n

namespace Pattern
variable (s : Pattern) {i j k : ℕ} {a b : ℝ}

def p := s.R-1
def A := (s.R*s.c^2-1)*s.n
def X := s.p*s.n
def L := s.A+s.c*s.X
def amp := s.R*s.c

theorem pos : 0 < s.R := zero_lt_one.trans s.ht
theorem cp : 0 < s.c := zero_lt_one.trans s.hc
theorem np : (0:ℝ) < s.n := by exact_mod_cast s.hn
theorem pp : 0 < s.p := sub_pos.mpr s.ht
theorem xp : 0 < s.X := mul_pos s.pp s.np
theorem contrast : 1 < s.amp := one_lt_mul_of_lt_of_le s.ht s.hc.le
theorem ap : 0 < s.amp := zero_lt_one.trans s.contrast
theorem square : 0 < s.c^2-1 := sub_pos.mpr (one_lt_pow₀ s.hc (by decide : 2 ≠ 0))

theorem sep : s.c^2*s.X < s.A := by
  apply sub_pos.mp
  rw [show s.A-s.c^2*s.X=(s.c^2-1)*s.n by unfold A X p;ring]
  exact mul_pos s.square s.np

theorem sep' : s.X < s.A := by
  apply sub_pos.mp
  rw [show s.A-s.X=s.R*(s.c^2-1)*s.n by unfold A X p;ring]
  exact mul_pos (mul_pos s.pos s.square) s.np

theorem Ap : 0 < s.A := s.xp.trans s.sep'
theorem AL : s.A < s.L := lt_add_of_pos_right _ (mul_pos s.cp s.xp)

theorem align : (s.A-s.X)/s.R=s.A-s.c^2*s.X := by
  rw [div_eq_iff s.pos.ne'];unfold A X p;ring

def cut : ℕ → ℝ
  | 0 => 0
  | j+1 => s.A+s.c*s.p*j

def bit (j : ℕ) : Bool := decide (j%2=0)
def tag (k : ℕ) := bit (s.n+k)

def table : Table Bool where
  N := s.n+1
  pos := Nat.succ_pos _
  T := s.cut
  zero := rfl
  ordered := by
    apply strictMono_nat_of_lt_succ
    intro j
    cases j with
    | zero => simpa [cut] using s.Ap
    | succ j =>
      simp only [cut,Nat.cast_add,Nat.cast_one]
      linarith only [mul_pos s.cp s.pp]
  k := fun m j => if j=0 then 1 else if m = bit j then 1/s.amp else s.amp
  kp := by intro m j;split_ifs <;> first | exact zero_lt_one | exact s.ap | exact one_div_pos.mpr s.ap

def node (k : ℕ) : ℝ := if k ≤ s.n then s.p*k else s.A+s.c*s.p*(k-(s.n:ℝ))
def reverse (x : ℝ) :=
  if x ≤ s.X then s.L-s.c*x else
  if x ≤ s.A then s.A-(x-s.X)/s.R else s.c*(s.L-x)

theorem inc : StrictMono s.node := by
  apply strictMono_nat_of_lt_succ
  intro k
  rcases lt_trichotomy k s.n with t|t|t
  · rw [node,node,if_pos t.le,if_pos (show k+1 ≤ s.n from t)]
    push_cast;linarith only [s.pp]
  · subst k
    rw [node,node,if_pos le_rfl,if_neg (Nat.not_succ_le_self _)]
    push_cast
    have a : s.p*s.n < s.A := s.sep'
    linarith only [a,mul_pos s.cp s.pp]
  rw [node,node,if_neg (not_le.mpr t),if_neg (by omega : ¬ k+1 ≤ s.n)]
  push_cast;linarith only [mul_pos s.cp s.pp]

theorem zero : s.node 0=0 := by simp [node]
theorem centre : s.node s.n=s.X := by simp [node,X]

theorem last : s.node (2*s.n)=s.L := by
  have t := s.hn
  rw [node,if_neg (by omega : ¬ 2*s.n ≤ s.n)]
  unfold L X;push_cast;ring

theorem length : s.table.L = s.node (2*s.n) := by
  rw [s.last];change s.A+s.c*s.p*s.n=_
  unfold L X;ring

theorem first : s.reverse 0=s.node (2*s.n) := by
  rw [last,reverse,if_pos s.xp.le];ring

theorem finish : s.reverse (s.node (2*s.n))=0 := by
  rw [last,reverse,if_neg (not_le.mpr (s.sep'.trans s.AL)),if_neg (not_le.mpr s.AL)];ring

theorem alt (k : ℕ) : s.tag k ≠ s.tag (k+1) := by
  simp only [tag,bit,ne_eq,decide_eq_decide];omega

theorem low (l : s.X ≤ a) (r : a ≤ s.A) :
    s.reverse a=s.A-(a-s.X)/s.R := by
  unfold reverse
  rw [if_pos r]
  split
  next e => rw [le_antisymm e l];unfold L;ring
  rfl

theorem high (l : s.A ≤ a) : s.reverse a=s.c*(s.L-a) := by
  unfold reverse
  rw [if_neg (not_le.mpr (s.sep'.trans_le l))]
  split
  next e => rw [le_antisymm e l,s.align];unfold L;ring
  rfl

theorem atX : s.reverse s.X = s.A := by rw [s.low le_rfl s.sep'.le];ring
theorem atA : s.reverse s.A=s.c^2*s.X := by rw [s.high le_rfl];unfold L;ring

theorem desc (o : a < b) : s.reverse b < s.reverse a := by
  have left {u t : ℝ} (e : u < t) (g : t ≤ s.X) : s.reverse t < s.reverse u := by
    rw [reverse,reverse,if_pos g,if_pos (e.le.trans g)]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left e s.cp) _
  have mid {u t : ℝ} (q : s.X ≤ u) (e : u < t) (g : t ≤ s.A) :
      s.reverse t < s.reverse u := by
    rw [s.low (q.trans e.le) g,s.low q (e.le.trans g)]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (sub_lt_sub_right e _) s.pos) _
  have right {u t : ℝ} (q : s.A ≤ u) (e : u < t) : s.reverse t < s.reverse u := by
    rw [s.high (q.trans e.le),s.high q]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left e _) s.cp
  rcases le_or_gt b s.X with g|g
  · exact left o g
  rcases le_or_gt s.A a with u|u
  · exact right u o
  rcases le_or_gt a s.X with l|l <;> rcases le_or_gt b s.A with r|r
  · exact (mid le_rfl g r).trans_le (by rcases l.eq_or_lt with e|e; rw [e]; exact (left e le_rfl).le)
  · have e := (right le_rfl r).trans (mid le_rfl s.sep' le_rfl)
    rcases l.eq_or_lt with z|z
    · rwa [z]
    exact e.trans (left z le_rfl)
  · exact mid l.le o r
  exact (right le_rfl r).trans (mid l.le u le_rfl)

end Pattern
end
end Diode.Bands

