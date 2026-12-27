import WideCap

/-! Two strings of rods and a joining rod will attain the graph cap. -/
namespace Diode.Bands.Alternating
noncomputable section
open Pattern Wide
variable (t : Alternating) {p i j : ℕ}

def left (p i : ℕ) := ((t.n:ℝ)-i)*(t.rate p*t.l)
def right (p i : ℕ) := ((t.n:ℝ)-i)*(t.l+t.D)/t.rate p

theorem total (p : ℕ) : t.rate p*t.den p=t.den p+t.D*(pairs t.n p:ℝ) := by
  rw [rate,add_mul,one_mul,div_mul_cancel₀ _ (t.den_pos p).ne']

theorem rate_limit (p : ℕ) : t.rate p*t.l ≤ t.l+t.D := by
  have a : (pairs t.n p:ℝ) ≤ t.n := by exact_mod_cast (min_le_right (p/2) t.n)
  have b : (pairs t.n p:ℝ)*t.l ≤ t.den p :=
    ((mul_le_mul_of_nonneg_right a t.lp.le).trans
      (le_add_of_nonneg_left t.ap.le)).trans (t.base_den p)
  rw [rate,add_mul,one_mul,div_mul_eq_mul_div]
  exact add_le_add le_rfl ((div_le_iff₀ (t.den_pos p)).mpr (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left b t.dp.le))

theorem left_ok (p : ℕ) (hi : i ≤ t.n) : 0 ≤ t.left p i ∧ t.left p i ≤ t.A := by
  have z : (i:ℝ) ≤ t.n := by exact_mod_cast hi
  unfold left
  constructor
  · exact mul_nonneg (sub_nonneg.mpr z) (mul_pos (t.rate_pos p) t.lp).le
  apply le_trans _ t.roomy.le
  exact mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) (t.rate_limit p)
    (mul_pos (t.rate_pos p) t.lp).le t.np.le

theorem right_ok (p : ℕ) (hi : i ≤ t.n) : 0 ≤ t.right p i ∧ t.right p i ≤ t.A := by
  have z : (i:ℝ) ≤ t.n := by exact_mod_cast hi
  have a := (add_pos t.lp t.dp).le
  unfold right
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr z) a) (t.rate_pos p).le
  apply (div_le_iff₀ (t.rate_pos p)).mpr
  have b := mul_le_mul_of_nonneg_right (sub_le_self (t.n:ℝ) (Nat.cast_nonneg (α:=ℝ) i)) a
  exact (b.trans t.roomy.le).trans (le_mul_of_one_le_right t.ap.le (t.rate_one p))

theorem link {x y X Y : ℝ} (m : Bool) (order : Y < y)
    (flux : t.d.K m X - t.d.K m x = t.rate p*(t.d.K m y - t.d.K m Y)) :
    Sized t.d.K false 1 x X y Y (t.rate p) 1 := by
  have g := sub_pos.mpr (t.d.strict m order)
  have z := Sized.rod (K:=t.d.K) (par:=false) m _ (one_div_pos.mpr g) x X y Y
  rw [flux,one_div_mul_cancel g.ne',mul_left_comm,one_div_mul_cancel g.ne',mul_one] at z
  exact z

theorem descend (p : ℕ) (hi : i < t.n) :
    Sized t.d.K false 1 (t.left p (i+1)) (t.left p i) (t.cut (i+1)) (t.cut i) (t.rate p) 1 := by
  apply t.link (bit (i+1)) (t.inc (Nat.lt_succ_self i))
  have a := t.left_ok p hi.le
  have b := t.left_ok p hi
  rw [t.common _ _ a.1 a.2,t.common _ _ b.1 b.2,t.step _ _ hi,if_pos rfl]
  unfold left
  push_cast
  ring

theorem ascend (p : ℕ) (hi : i < t.n) :
    Sized t.d.K false 1 (t.cut i) (t.cut (i+1)) (t.right p i) (t.right p (i+1)) (t.rate p) 1 := by
  let m := !(bit (i+1))
  have ne : m ≠ bit (i+1) := by simp [m]
  have e : t.right p i-t.right p (i+1)=(t.l+t.D)/t.rate p := by
    unfold right
    push_cast
    ring
  have o : 0 < t.right p i-t.right p (i+1) :=
    e.symm ▸ div_pos (add_pos t.lp t.dp) (t.rate_pos p)
  apply t.link m (sub_pos.mp o)
  have a := t.right_ok p hi.le
  have b := t.right_ok p hi
  rw [t.common _ _ a.1 a.2,t.common _ _ b.1 b.2,t.step _ _ hi,if_neg ne,e,
    mul_div_cancel₀ _ (t.rate_pos p).ne']

theorem prefix_chain {X Y : ℝ}
    (finish : Sized t.d.K false 1 (t.left p j) X (t.cut j) Y (t.rate p) 1)
    (lo : j ≤ i) (hi : i ≤ t.n) :
    Sized t.d.K false (i-j+1) (t.left p i) X (t.cut i) Y (t.rate p) 1 := by
  induction i with
  | zero =>
    have e : j=0 := by omega
    subst j;exact finish
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le lo with z|z
    · subst j;simpa using finish
    rw [show i+1-j+1=1+(i-j+1) by omega]
    exact .join (t.descend p hi) (ih (by omega) (by omega))

end
end Diode.Bands.Alternating

