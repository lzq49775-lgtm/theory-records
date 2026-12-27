import PulseThermal.Model

/-! A kernel-checkable enclosure of exp(-a/b). All executable endpoints
are natural numbers. The proofs use only 1+x ≤ exp x and repeated squaring. -/

set_option exponentiation.threshold 1500
noncomputable section
namespace PulseThermal.Dyadic

def bits : ℕ := 870
def steps : ℕ := 406
def den : ℕ := 2^bits
def n : ℕ := 2^steps
def val (a b : ℕ) := (a:ℝ)/b

theorem val_nonneg (a b : ℕ) : 0 ≤ val a b := by unfold val; positivity

theorem val_le {a b c : ℕ} (hb : 0 < b) : val a b ≤ val c b ↔ a ≤ c := by
  unfold val
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast hb : (0:ℝ)<b)]
  exact Nat.cast_le

theorem down {a b : ℕ} (hb : 0 < b) : ((a/b:ℕ):ℝ) ≤ val a b := by
  rw [val,le_div_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem up {a b : ℕ} (hb : 0 < b) : val a b ≤ ((a/b+1:ℕ):ℝ) := by
  rw [val,div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)]
  have ht : a ≤ (a/b+1)*b := by rw [Nat.add_mul,one_mul]; exact (Nat.lt_div_mul_add hb).le
  exact_mod_cast ht

theorem posDen : 0 < den := pow_pos (by norm_num) _
theorem posN : 0 < n := pow_pos (by norm_num) _

/-- One extra bin for upward rounding. The argument to Nat.pow is evaluated once. -/
def sq (padding u : ℕ) : ℕ → ℕ
  | 0 => u
  | j+1 => Nat.add (Nat.div (Nat.pow (sq padding u j) 2) den) padding

theorem sq_low (u j : ℕ) : val (sq 0 u j) den ≤ (val u den)^(2^j:ℕ) := by
  induction j with
  | zero => simp [sq]
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (val_nonneg _ _) ih 2)
    let z := sq 0 u k
    have hd : (0:ℝ)<den := by exact_mod_cast posDen
    change val (z^2/den) den ≤ (val z den)^2
    have h := div_le_div_of_nonneg_right (down (a := z^2) posDen) hd.le
    unfold val at h ⊢
    rw [Nat.cast_pow,div_div] at h
    rw [div_pow,pow_two (den:ℝ)]
    exact h

theorem sq_high (u j : ℕ) : (val u den)^(2^j:ℕ) ≤ val (sq 1 u j) den := by
  induction j with
  | zero => simp [sq]
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul]
    apply le_trans (pow_le_pow_left₀ (pow_nonneg (val_nonneg _ _) _) ih 2)
    let z := sq 1 u k
    have hd : (0:ℝ)<den := by exact_mod_cast posDen
    change (val z den)^2 ≤ val (z^2/den+1) den
    have h := div_le_div_of_nonneg_right (up (a := z^2) posDen) hd.le
    unfold val at h ⊢
    rw [Nat.cast_pow,div_div] at h
    rw [div_pow,pow_two (den:ℝ)]
    exact h

def below (a b : ℕ) := sq 0 ((b*n-a)*den/(b*n)) steps
def above (a b : ℕ) := sq 1 ((b*n)*den/(b*n+a)+1) steps

theorem small_low (a : ℕ) {m : ℕ} (hm : 0 < m) :
    val ((m-a)*den/m) den ≤ Real.exp (-(val a m)) := by
  have hd : (0:ℝ)<den := by exact_mod_cast posDen
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  rcases le_total a m with ha|ha
  · have h := div_le_div_of_nonneg_right (down (a := (m-a)*den) hm) hd.le
    exact h.trans (le_trans (by
      unfold val
      rw [Nat.cast_mul,Nat.cast_sub ha,mul_div_right_comm,mul_div_cancel_right₀ _ hd.ne',sub_div,div_self hm'.ne']
      linarith) (Real.add_one_le_exp (-(val a m))))
  · rw [Nat.sub_eq_zero_of_le ha,zero_mul,Nat.zero_div]
    simpa [val] using (Real.exp_pos (-(val a m))).le

theorem small_high (a : ℕ) {m : ℕ} (hm : 0 < m) :
    Real.exp (-(val a m)) ≤ val (m*den/(m+a)+1) den := by
  have hd : (0:ℝ)<den := by exact_mod_cast posDen
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have h := div_le_div_of_nonneg_right (up (a := m*den)
    (show 0 < m+a from Nat.add_pos_left hm a)) hd.le
  rw [Real.exp_neg]
  apply le_trans _ h
  have he := one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (val_nonneg a m) zero_lt_one)
    (Real.add_one_le_exp (val a m))
  rw [one_div] at he
  apply (show (Real.exp (val a m))⁻¹ ≤ (val a m+1)⁻¹ by simpa [one_div] using he).trans
  unfold val
  rw [Nat.cast_mul,Nat.cast_add,mul_div_right_comm,mul_div_cancel_right₀ _ hd.ne']
  apply le_of_eq
  field_simp
  ring_nf
  simp

theorem exponential (a : ℕ) {b : ℕ} (hb : 0 < b) :
    val (below a b) den ≤ Real.exp (-(val a b)) ∧
      Real.exp (-(val a b)) ≤ val (above a b) den := by
  have h := Nat.mul_pos hb posN
  have he : Real.exp (-(val a b)) = Real.exp (-(val a (b*n))) ^ n := by
    rw [← Real.exp_nat_mul]
    have hb' : (0:ℝ)<b := by exact_mod_cast hb
    have hn : (0:ℝ)<n := by exact_mod_cast posN
    congr 1
    unfold val
    rw [Nat.cast_mul]
    field_simp
    ring
  rw [he]
  exact ⟨(sq_low _ steps).trans (pow_le_pow_left₀ (val_nonneg _ _) (small_low a h) n),
    (pow_le_pow_left₀ (Real.exp_pos _).le (small_high a h) n).trans (sq_high _ steps)⟩

end PulseThermal.Dyadic
