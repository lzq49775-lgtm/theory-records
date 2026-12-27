import Fewer

/-! Additive bounds for losses between consecutive band midpoints. -/
namespace Diode.Bands.Pattern
noncomputable section
variable (s : Pattern) {x X y Y : ℝ} {m : Bool} {i j : ℕ}

def per := min s.miss (2*s.R*s.leanDrop)
def front (m : Bool) (x : ℝ) := s.upper x - s.table.K m x
def back (m : Bool) (x : ℝ) := 2*s.R*((s.table.K m x-s.lower x)/(s.amp+1))

theorem perPos : 0 < s.per := lt_min s.missPos (mul_pos (mul_pos (by norm_num) s.pos) s.dropPos)

def Pays (m : Bool) (low : Prop) (D : ℝ → ℝ) : Prop :=
  (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ s.table.L → D a ≤ D b) ∧
  (∀ {a b : ℝ}, 0 ≤ a → b ≤ s.table.L → s.portion m a b low → s.per ≤ D b - D a)

theorem frontPays (m : Bool) : s.Pays m True (s.front m) := by
  refine ⟨?_,?_⟩
  · intro a b l o r
    unfold front
    linarith only [(s.controls m l o r).1]
  intro a b l r e
  apply (min_le_left _ _).trans
  unfold front
  linarith only [s.wrongF e l r]

theorem backPays (m : Bool) : s.Pays m False (s.back m) := by
  have p : 0 < s.amp+1 := add_pos s.ap zero_lt_one
  have t : 0 < 2*s.R := mul_pos (by norm_num) s.pos
  refine ⟨?_,?_⟩
  · intro a b l o r
    unfold back
    apply mul_le_mul_of_nonneg_left _ t.le
    apply div_le_div_of_nonneg_right _ p.le
    linarith only [(s.controls m l o r).2]
  intro a b l r e
  apply (min_le_right _ _).trans
  unfold back
  rw [← mul_sub,← sub_div]
  apply mul_le_mul_of_nonneg_left _ t.le
  have q : s.leanDrop = s.miss/(s.amp+1) := by
    rw [eq_div_iff p.ne']
    have a := s.ap
    unfold leanDrop miss
    field_simp;ring
  rw [q]
  apply div_le_div_of_nonneg_right _ p.le
  linarith only [(s.wrongR e l r).2]

variable {s} {D : ℝ → ℝ} {low : Prop}

theorem Pays.pair (d : s.Pays m low D) (h : i+1 < s.n) :
    s.per ≤ D (s.mid (i+1))-D (s.mid i) := by
  classical
  apply d.2 (s.Ap.trans (s.midHi i)).le (s.midEnd h).le
  by_cases e : m=bit (i+1) ↔ low
  · refine ⟨i,by omega,s.mid i,le_rfl,?_,le_add_of_nonneg_right s.half_pos.le,(s.next i).le,e⟩
    rw [s.next]
    exact le_add_of_nonneg_right s.half_pos.le
  have a : m=bit (i+1+1) ↔ low := by
    have g : bit (i+1) ≠ bit (i+1+1) := by
      simp only [bit,ne_eq,decide_eq_decide];omega
    by_cases l : low <;> cases m <;> cases u : bit (i+1) <;> cases v : bit (i+1+1) <;>
      simp_all only [not_false_eq_true,ne_eq,not_true_eq_false,iff_true,iff_false,
        Bool.true_eq_false,Bool.false_eq_true]
  refine ⟨i+1,h,s.start (i+1),?_,le_rfl,le_rfl,?_,a⟩
  · rw [← s.next];exact le_add_of_nonneg_right s.half_pos.le
  rw [← s.next (i+1)];exact le_add_of_nonneg_right s.half_pos.le

theorem Pays.many (d : s.Pays m low D) (o : i ≤ j) (h : j < s.n) :
    s.per*((j:ℝ)-i) ≤ D (s.mid j)-D (s.mid i) := by
  induction j with
  | zero =>
    have := Nat.eq_zero_of_le_zero o
    subst i;simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le o with t|t
    · rw [t];simp
    have z := ih (Nat.le_of_lt_succ t) (by omega)
    push_cast
    linarith only [z,d.pair h]

theorem Pays.tail (d : s.Pays m low D) (p : i < s.index X) (r : X ≤ s.table.L) :
    s.per*((s.index X:ℝ)-i-1) ≤ D X-D (s.mid i) := by
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show s.index X ≠ 0 by omega)
  have a := (s.idx X).2.1 j (by omega)
  have b := (s.idx X).1
  have z := d.many (show i ≤ j by omega) (by omega)
  have q := d.1 (s.Ap.trans (s.midHi j)).le a r
  rw [e];push_cast;linarith only [z,q]

theorem Pays.ordinary (d : s.Pays m low D) (l : 0 ≤ x) (o : x ≤ X) (r : X ≤ s.table.L) :
    s.per*((s.index X:ℝ)-s.index x-1) ≤ D X-D x := by
  rcases lt_or_ge (s.index x) (s.index X) with h|h
  · have a := (s.idx X).1
    have t := (s.idx x).2.2 _ le_rfl (h.trans_le a)
    have q := d.1 l t.le ((s.idx X).2.1 _ h |>.trans r)
    linarith only [q,d.tail h r]
  have j : (s.index X:ℝ) ≤ s.index x := by exact_mod_cast h
  exact (mul_nonpos_of_nonneg_of_nonpos s.perPos.le (by linarith only [j])).trans
    (sub_nonneg.mpr (d.1 l o r))

theorem Pays.extra (d : s.Pays m low D) (l : 0 ≤ x) (u : x ≤ s.A)
    (o : s.mid 0 ≤ X) (r : X ≤ s.table.L) (e : m=bit 1 ↔ low) :
    s.per*((s.index X:ℝ)-s.index x) ≤ D X-D x := by
  have p : 0 < s.index X := by
    by_contra h
    exact (not_le.mpr ((s.idx X).2.2 0 (by omega) s.hn)) o
  have a := d.2 l (s.midEnd s.hn).le (s.firstPortion m low e u le_rfl)
  have b := d.tail p r
  have q := mul_nonneg s.perPos.le (Nat.cast_nonneg (α:=ℝ) (s.index x))
  norm_num at b
  linarith only [a,b,q]

end
end Diode.Bands.Pattern
