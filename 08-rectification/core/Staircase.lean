import ShortRods

/-! Exact performance for an even shortage in the alternating library. -/
namespace Diode.Bands
noncomputable section
namespace Short
variable {n k i j : ℕ} (h : 0 < n) (hk : k ≤ n) (even : ∃ q : ℕ, k=2*q)
include hk even

private theorem first (hi : 1 ≤ i) (p : i ≤ n) :
    Sized (halfFamily n h).table.K false i (left n k i) ((halfFamily n h).start k)
      ((halfFamily n h).start i) (right n k k) (chainCap n k) 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with z|z
    · subst i;exact central h hk even
    have w := Sized.join (before h hk p) (ih z (by omega))
    rw [Nat.add_comm 1 i] at w
    exact w

private theorem full (l : k ≤ j) (q : j ≤ n) :
    Sized (halfFamily n h).table.K false (n+(j-k)) (left n k n) ((halfFamily n h).start j)
      ((halfFamily n h).start n) (right n k j) (chainCap n k) 1 := by
  induction j with
  | zero =>
    have z : k = 0 := by omega
    subst k
    simpa using first h hk even h le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le l with z|z
    · subst k
      simpa using first h hk even h le_rfl
    rw [show n+(j+1-k)=n+(j-k)+1 by omega]
    exact .join (ih (by omega) (by omega)) (after h hk q)

theorem attain :
    Sized (halfFamily n h).table.K false (2*n-k) 0 (halfFamily n h).table.L
      (halfFamily n h).table.L 0 (chainCap n k) 1 := by
  have w := full h hk even hk le_rfl
  have e : (halfFamily n h).start n=(halfFamily n h).table.L := (halfFamily n h).endStart
  rw [show n+(n-k)=2*n-k by omega,e] at w
  simpa only [left,right,sub_self,zero_mul] using w

end Short

theorem exact_short (n : ℕ) (h : 0 < n) (k : ℕ) (hk : k ≤ n) (even : ∃ q : ℕ, k=2*q) :
    let d := (halfFamily n h).table
    Sized d.K false (2*n-k) 0 d.L d.L 0 (chainCap n k) 1 ∧
    d.Built (2*n-k) (chainCap n k) 1 ∧
    (∀ (p : ℕ) (f r : ℝ), p+k ≤ 2*n → Sized d.K true p 0 d.L d.L 0 f r →
      0 < f → 0 < r → ratio f r ≤ chainCap n k) ∧
    ∀ (p : ℕ) (f r : ℝ), p+k ≤ 2*n → d.Built p f r → ratio f r ≤ 10*n/(4*n+k) := by
  have w := Short.attain h hk even
  exact ⟨w,w.built,fun _ _ _ => sp_curve n h hk,fun _ _ _ a b => budget_curve n h b hk a⟩

theorem exact_half (n : ℕ) (h : 0 < n) (even : ∃ q : ℕ, n=2*q) :
    let d := (halfFamily n h).table
    Sized d.K false n 0 d.L d.L 0 (7/4) 1 ∧
    d.Built n (7/4) 1 ∧
    (∀ (p : ℕ) (f r : ℝ), p ≤ n → Sized d.K true p 0 d.L d.L 0 f r →
      0 < f → 0 < r → ratio f r ≤ 7/4) ∧
    ∀ (p : ℕ) (f r : ℝ), p ≤ n → d.Built p f r → ratio f r ≤ 2 := by
  have a : (0:ℝ) < n := by exact_mod_cast h
  have e : chainCap n n=7/4 := by
    unfold chainCap
    field_simp
    ring
  have w := Short.attain h le_rfl even
  rw [show 2*n-n=n by omega,e] at w
  refine ⟨w,w.built,fun _ _ _ => sp_half_cap n h,fun p f r t net => ?_⟩
  exact ((half_budget n h).2.2.2.2 p f r net).2 t

end
end Diode.Bands

