import WideLinks

/-! At most n rods. Use p-1 descending bands, then one final rod which
also carries every remaining change in the forward experiment. -/
namespace Diode.Bands.Alternating
noncomputable section
open Pattern Wide
variable (t : Alternating) {p i : ℕ}

private theorem saved (x : 1 ≤ p) (y : p ≤ t.n) (z : i=t.n+1-p) :
    highs (bit i) i=remPairs t.n p ∧ highs (bit i) t.n=remPairs t.n p+pairs t.n p := by
  unfold remPairs pairs highs bit
  simp only [decide_eq_true_eq]
  split <;> omega

theorem last_small (x : 1 ≤ p) (y : p ≤ t.n) (z : i=t.n+1-p) :
    Sized t.d.K false 1 (t.left p i) t.d.L (t.cut i) 0 (t.rate p) 1 := by
  let m := bit i
  apply t.link m (t.cut_pos i)
  have hl : i ≤ t.n := by omega
  obtain ⟨a,b⟩ := t.saved x y z
  have start_eq : t.d.K m (t.cut i) = t.den p - ((t.n:ℝ)-i)*t.l := by
    unfold m den B
    rw [t.coordinate _ hl,a]
    ring
  have end_eq : t.d.K m t.d.L=t.den p+t.D*(pairs t.n p:ℝ) := by
    unfold m den
    rw [t.mass,b,Nat.cast_add]
    ring
  have a0 := t.left_ok p hl
  rw [end_eq,start_eq,t.common _ _ a0.1 a0.2,t.k0,sub_zero]
  unfold left
  linarith only [t.total p]

theorem small_chain (x : 1 ≤ p) (y : p ≤ t.n) :
    Sized t.d.K false p 0 t.d.L t.d.L 0 (t.rate p) 1 := by
  let i := t.n+1-p
  have le : i ≤ t.n := by unfold i;omega
  have w := t.prefix_chain (t.last_small x y (rfl : i=t.n+1-p)) le le_rfl
  rw [show t.n-i+1=p by unfold i;omega,t.finish] at w
  simpa [left] using w

end
end Diode.Bands.Alternating

