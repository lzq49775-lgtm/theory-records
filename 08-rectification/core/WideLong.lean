import WideLinks

/-! For more than n rods spend exactly twice the number of pairs.
First descend to the lowest outer band, then make a transition and
ascend the selected forward bands. -/
namespace Diode.Bands.Alternating
noncomputable section
open Pattern Wide
variable (t : Alternating) {p k i : ℕ} (long : t.n < p) (key : k+2*pairs t.n p=2*t.n)
include long key

theorem join_long :
    Sized t.d.K false 1 (t.left p 1) (t.cut k) (t.cut 1) (t.right p k) (t.rate p) 1 := by
  have hk : k ≤ t.n := by unfold pairs at key;omega
  have eq : (k:ℝ)+2*(pairs t.n p:ℝ)=2*(t.n:ℝ) := by exact_mod_cast key
  have k0 : 2*(highs false k:ℝ)=k := by
    have g : 2*highs false k=k := by simp only [highs,if_false,Bool.false_eq_true];omega
    exact_mod_cast g
  have zero : remPairs t.n p=0 := by unfold remPairs;omega
  have a := t.left_ok p t.hn
  have b := t.right_ok p hk
  have high : t.A < t.cut 1 := by
    have u := t.inc (by decide : 0 < 1)
    rwa [t.start] at u
  apply t.link false (b.2.trans_lt high)
  have end_eq : t.d.K false (t.cut k)=t.A+k*t.l+t.D*k/2 := by
    rw [t.coordinate false hk]
    linarith only [congrArg (fun z => t.D*z) k0]
  have first_eq : t.d.K false (t.cut 1)=t.A+t.l := by
    rw [t.coordinate false t.hn,show highs false 1=0 by rfl,Nat.cast_zero,Nat.cast_one]
    ring
  have rv : t.rate p*t.right p k=((t.n:ℝ)-k)*(t.l+t.D) := mul_div_cancel₀ _ (t.rate_pos p).ne'
  have tt := t.total p
  rw [den,zero,Nat.cast_zero,mul_zero,add_zero,B] at tt
  rw [end_eq,first_eq,t.common _ _ a.1 a.2,t.common _ _ b.1 b.2,left,Nat.cast_one]
  linarith only [tt,rv,congrArg (fun z => t.D*z) eq]

private theorem joined (lo : k ≤ i) (hi : i ≤ t.n) :
    Sized t.d.K false (t.n+(i-k)) (t.left p t.n) (t.cut i)
      (t.cut t.n) (t.right p i) (t.rate p) 1 := by
  have first : Sized t.d.K false t.n (t.left p t.n) (t.cut k)
      (t.cut t.n) (t.right p k) (t.rate p) 1 := by
    have w := t.prefix_chain (t.join_long long key) t.hn le_rfl
    rwa [show t.n-1+1=t.n by have := t.hn;omega] at w
  induction i with
  | zero =>
    have e : k=0 := by omega
    subst k;simpa using first
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le lo with z|z
    · subst k;simpa using first
    rw [show t.n+(i+1-k)=t.n+(i-k)+1 by omega]
    exact .join (ih (by omega) (by omega)) (t.ascend p hi)

omit key in
theorem long_chain :
    Sized t.d.K false (2*pairs t.n p) 0 t.d.L t.d.L 0 (t.rate p) 1 := by
  let k := 2*t.n-2*pairs t.n p
  have g : k+2*pairs t.n p=2*t.n := by unfold k pairs;omega
  have le : k ≤ t.n := by unfold k pairs;omega
  have w := t.joined long g le le_rfl
  rw [show t.n+(t.n-k)=2*pairs t.n p by omega,t.finish] at w
  simpa [left,right] using w

end
end Diode.Bands.Alternating

