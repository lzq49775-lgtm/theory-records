import Wide

/-! A single explicit two-law library for each n. An exact answer for
every positive rod budget, allowing arbitrary finite wiring. -/
namespace Diode.Bands.Wide
noncomputable section

/-- The additions, subtraction, division by 2 and minimum inside casts
are natural-number operations. The final quotient is a real number. -/
def answer (n p : ℕ) : ℝ :=
  1+(min (p/2) n:ℕ)/(3*(n:ℝ)+((n+1-p)/2:ℕ))

theorem formula (n : ℕ) (h : 0 < n) (p : ℕ) : (calibrated n h).rate p=answer n p := by
  have q : (calibrated n h).B=6*(n:ℝ) := by
    change (lib n h).A+n*(1/4:ℝ)=_
    rw [width h];ring
  rw [Alternating.rate,Alternating.den,q]
  change 1+2*(pairs n p:ℝ)/(6*(n:ℝ)+2*(remPairs n p:ℝ))=answer n p
  unfold remPairs pairs answer
  rw [show (6:ℝ)*n+2*(((n+1-p)/2:ℕ):ℝ)=2*(3*(n:ℝ)+(((n+1-p)/2:ℕ):ℝ)) by ring]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem witness (n : ℕ) (h : 0 < n) (p : ℕ) (hp : 0 < p) :
    let d := (lib n h).table
    Sized d.K false (used n p) 0 d.L d.L 0 (answer n p) 1 := by
  dsimp only
  rw [← formula n h p]
  exact (calibrated n h).witness p hp

/-- Both directions of heat flow and every rod budget are covered.
The witness uses a pure series chain from the very same table. -/
theorem exact_curve (n : ℕ) (h : 0 < n) (p : ℕ) (hp : 0 < p) :
    let d := (lib n h).table
    d.N=n+1 ∧ d.Optimal (4/3) ∧ used n p ≤ p ∧
    Sized d.K false (used n p) 0 d.L d.L 0 (answer n p) 1 ∧
    d.Built (used n p) (answer n p) 1 ∧ ratio (answer n p) 1=answer n p ∧
    ∀ (q : ℕ) (f r : ℝ), q ≤ p → d.Built q f r → ratio f r ≤ answer n p := by
  have W := witness n h p hp
  refine ⟨rfl,(lib n h).optimal,(spend n p).1,W,W.built,?_,?_⟩
  · have a : 1 ≤ answer n p := ((calibrated n h).rate_one p).trans_eq (formula n h p)
    rw [ratio,max_eq_left a,min_eq_right a,div_one]
  exact fun _ _ _ q s => ((calibrated n h).graph_cap s.integrated q).trans_eq (formula n h p)

/-- The exact best value at half the original rod count, for even n. -/
theorem half (n : ℕ) (h : 0 < n) (even : n%2=0) :
    let d := (lib n h).table
    d.Built n (7/6) 1 ∧ d.Built (2*n) (4/3) 1 ∧
    ∀ (q : ℕ) (f r : ℝ), q ≤ n → d.Built q f r → ratio f r ≤ 7/6 := by
  have nn : (0:ℝ) < n := by exact_mod_cast h
  have e : answer n n=7/6 := by
    have u : 2*(((n/2:ℕ):ℝ))=n := by
      exact_mod_cast (show 2*(n/2)=n by omega)
    unfold answer
    rw [min_eq_left (by omega : n/2 ≤ n),show (n+1-n)/2=0 by omega,Nat.cast_zero,add_zero]
    field_simp
    linarith only [u]
  have W := (exact_curve n h n h).2.2.2.2
  dsimp only at W ⊢
  rw [e,used,if_pos le_rfl] at W
  exact ⟨W.1,(lib n h).chain.built,W.2.2⟩

end
end Diode.Bands.Wide


