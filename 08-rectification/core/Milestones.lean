import Realise

/-! Midpoints of outer bands. The score counts the midpoints crossed
in the two experiments, with opposite orientations. -/
namespace Diode.Bands
noncomputable section

def rank {ι V : Type} (u : V → ℝ) : List (Rod ι V) → ℝ → ℕ
  | [],_ => 0
  | k::l,x => (if max (u k.a) (u k.b) ≤ x then 1 else 0)+rank u l x

variable {ι V : Type} {u : V → ℝ} {es : List (Rod ι V)} {x X y Y : ℝ}

theorem rank_le (u : V → ℝ) (es : List (Rod ι V)) (x : ℝ) : rank u es x ≤ es.length := by
  induction es with
  | nil => rfl
  | cons k l ih => rw [rank,List.length_cons];split <;> omega

theorem rank_mono (u : V → ℝ) (es : List (Rod ι V)) (o : x ≤ X) :
    rank u es x ≤ rank u es X := by
  induction es with
  | nil => exact le_rfl
  | cons k l ih =>
    rw [rank,rank]
    split_ifs <;> first | omega | linarith

theorem rank_lt {k : Rod ι V} (h : k ∈ es) (l : x < max (u k.a) (u k.b))
    (r : max (u k.a) (u k.b) ≤ X) : rank u es x < rank u es X := by
  induction es with
  | nil => simp at h
  | cons i t ih =>
    have o := l.le.trans r
    rw [rank,rank]
    rcases List.mem_cons.mp h with e|e
    · subst i;rw [if_neg (not_le.mpr l),if_pos r]
      have := rank_mono u t o
      omega
    have := ih e
    split_ifs <;> first | omega | linarith

namespace Pattern
variable (s : Pattern) {i j k : ℕ}

def half := s.c*s.p/2
def start (j : ℕ) := s.A+s.c*s.p*j
def mid (j : ℕ) := s.start j+s.half

theorem half_pos : 0 < s.half := div_pos (mul_pos s.cp s.pp) (by norm_num)

theorem startInc : StrictMono s.start :=
  fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left
    (Nat.cast_lt.mpr h) (mul_pos s.cp s.pp)) _

theorem midInc : StrictMono s.mid :=
  fun _ _ h => add_lt_add_right (s.startInc h) _

theorem midHi (j : ℕ) : s.A < s.mid j := by
  have h := s.startInc.monotone (Nat.zero_le j)
  rw [show s.start 0=s.A by simp [start]] at h
  exact h.trans_lt (lt_add_of_pos_right _ s.half_pos)

theorem next (j : ℕ) : s.mid j+s.half=s.start (j+1) := by
  unfold mid half start;push_cast;ring

theorem endStart : s.start s.n=s.table.L := by
  rw [s.length,s.last];unfold start L X;ring

theorem midEnd (h : j < s.n) : s.mid j < s.table.L := by
  have t : s.mid j < s.start (j+1) := by rw [← s.next];exact lt_add_of_pos_right _ s.half_pos
  exact t.trans_le ((s.startInc.monotone h).trans_eq s.endStart)

private theorem splitAt (n : ℕ) (x : ℝ) : ∃ k, k ≤ n ∧
    (∀ j < k, s.mid j ≤ x) ∧ (∀ j, k ≤ j → j < n → x < s.mid j) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by intros;omega,by intros;omega⟩
  | succ n ih =>
    rcases le_or_gt (s.mid n) x with h|h
    · exact ⟨n+1,le_rfl,fun j hj => (s.midInc.monotone
        (Nat.le_of_lt_succ hj)).trans h,by intros;omega⟩
    obtain ⟨k,t,p,q⟩ := ih
    refine ⟨k,by omega,p,?_⟩
    intro j hj hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with u|u
    · exact q j hj u
    rwa [u]

def index (x : ℝ) := Classical.choose (s.splitAt s.n x)
theorem idx (x : ℝ) : s.index x ≤ s.n ∧
    (∀ j < s.index x, s.mid j ≤ x) ∧ (∀ j, s.index x ≤ j → j < s.n → x < s.mid j) :=
  Classical.choose_spec (s.splitAt s.n x)

theorem atZero : s.index 0=0 := by
  by_contra h
  have t := (s.idx 0).2.1 0 (by omega)
  exact (not_le.mpr (s.Ap.trans (s.midHi 0))) t

theorem atTop : s.index s.table.L=s.n := by
  have u := s.idx s.table.L
  by_contra h
  have p : s.index s.table.L<s.n := by omega
  exact (not_le.mpr (s.midEnd p)) (u.2.2 _ le_rfl p).le

def score (x y : ℝ) := s.index x+s.n-s.index y

theorem scoreZero : s.score 0 s.table.L=0 := by simp [score,s.atZero,s.atTop]
theorem scoreEnd : s.score s.table.L 0=2*s.n := by rw [score,s.atZero,s.atTop];omega

/-- A rod with a specified status over a full half-band. The status
is whether the rod uses the low conductivity on that band. -/
def portion (m : Bool) (a b : ℝ) (low : Prop) :=
  ∃ k < s.n, ∃ t, a ≤ t ∧ t+s.half ≤ b ∧ s.start k ≤ t ∧ t+s.half ≤ s.start (k+1) ∧
    ((m=bit (k+1)) ↔ low)

theorem twoMarks (m : Bool) (low : Prop) (h : s.index x+2 ≤ s.index X) :
    s.portion m x X low := by
  classical
  let i := s.index x
  have t := s.idx X
  have q : i+1 < s.n := by unfold i;omega
  have a : x ≤ s.mid i := ((s.idx x).2.2 _ le_rfl (by omega)).le
  have b : s.mid (i+1) ≤ X := t.2.1 _ (by unfold i;omega)
  by_cases e : m=bit (i+1) ↔ low
  · refine ⟨i,by omega,s.mid i,a,?_,le_add_of_nonneg_right s.half_pos.le,(s.next i).le,e⟩
    rw [s.next]
    exact (le_add_of_nonneg_right s.half_pos.le).trans b
  have c : m=bit (i+1+1) ↔ low := by
    have g : bit (i+1) ≠ bit (i+1+1) := by
      simp only [bit,ne_eq,decide_eq_decide];omega
    by_cases l : low <;> cases m <;> cases u : bit (i+1) <;> cases v : bit (i+1+1) <;>
      simp_all only [not_false_eq_true,ne_eq,not_true_eq_false,iff_true,iff_false,
        Bool.true_eq_false,Bool.false_eq_true]
  refine ⟨i+1,q,s.start (i+1),?_,b,le_rfl,?_,c⟩
  · rw [← s.next];exact a.trans (le_add_of_nonneg_right s.half_pos.le)
  · rw [← s.next (i+1)];exact le_add_of_nonneg_right s.half_pos.le

theorem firstPortion (m : Bool) (low : Prop) (e : m=bit 1 ↔ low)
    (l : x ≤ s.A) (r : s.mid 0 ≤ X) : s.portion m x X low := by
  refine ⟨0,s.hn,s.start 0,?_,r,le_rfl,?_,e⟩
  · simpa [start] using l
  · rw [← s.next];exact le_add_of_nonneg_right s.half_pos.le

theorem missed (m : Bool) (l : ¬(s.A ≤ x ∧ s.A ≤ y)) (r : ¬(s.A ≤ X ∧ s.A ≤ Y))
    (h : s.score x y+1 < s.score X Y) :
    s.portion m x X True ∨ s.portion m Y y False := by
  by_cases q : s.index x+2 ≤ s.index X
  · exact Or.inl (s.twoMarks m True q)
  by_cases t : s.index Y+2 ≤ s.index y
  · exact Or.inr (s.twoMarks m False t)
  unfold score at h
  have h1 := (s.idx Y).1
  have h2 := (s.idx y).1
  have a := (s.idx X).2.1 0 (by omega)
  have b := (s.idx y).2.1 0 (by omega)
  by_cases e : m=bit 1
  · have p : x ≤ s.A := le_of_not_gt (fun u => l ⟨u.le,(s.midHi 0).le.trans b⟩)
    exact Or.inl (s.firstPortion m True (iff_true_intro e) p a)
  have p : Y ≤ s.A := le_of_not_gt (fun u => r ⟨(s.midHi 0).le.trans a,u.le⟩)
  exact Or.inr (s.firstPortion m False (iff_false_intro e) p b)

end Pattern
end
end Diode.Bands

