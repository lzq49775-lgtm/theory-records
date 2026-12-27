import WideLoad

/-! The exact unrestricted cap for an alternating pair with a wide
common band. Ratios are compared to a single auxiliary unit load. -/
namespace Diode.Bands.Alternating
noncomputable section
open Pattern Response Wide
variable (t : Alternating) {p q : ℕ} {V : Type} {a b : V} {u v : V → ℝ}
variable {es : List (Rod Bool V)} {f r : ℝ}

def den (p : ℕ) : ℝ := t.B+t.D*(remPairs t.n p:ℝ)
def rate (p : ℕ) : ℝ := 1+t.D*(pairs t.n p:ℝ)/t.den p

theorem base_den (p : ℕ) : t.B ≤ t.den p :=
  le_add_of_nonneg_right (mul_nonneg t.dp.le (Nat.cast_nonneg _))

theorem den_pos (p : ℕ) : 0 < t.den p := t.bp.trans_le (t.base_den p)

theorem rate_one (p : ℕ) : 1 ≤ t.rate p :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg t.dp.le (Nat.cast_nonneg _)) (t.den_pos p).le)

theorem rate_pos (p : ℕ) : 0 < t.rate p := zero_lt_one.trans_le (t.rate_one p)

theorem rate_full (le : 2*t.n ≤ p) : t.rate p=1+t.D*t.n/t.B := by
  have a : pairs t.n p=t.n := by unfold pairs;omega
  have b : remPairs t.n p=0 := by unfold remPairs;omega
  rw [rate,den,a,b,Nat.cast_zero,mul_zero,add_zero]

private theorem direction (s : t.d.State a b u v es f r)
    (hf : 0 < f) (hr : 0 < r) (small : es.length ≤ p) :
    f ≤ t.rate p*r := by
  obtain ⟨H,w⟩ := balance s hf
  let d := H b-H a
  have low := t.reverse_floor s w hr
  have pos : 0 < d := pos_of_mul_pos_right (t.bp.trans_le low) hr.le
  have required (gain : (f-r)*d ≤ t.D*(pairs t.n p:ℝ)) (cold : t.den p ≤ r*d) :
      f ≤ t.rate p*r := by
    have w1 := div_mul_cancel₀ (t.D*(pairs t.n p:ℝ)) (t.den_pos p).ne'
    have w2 := mul_le_mul_of_nonneg_left cold (div_nonneg
        (mul_nonneg t.dp.le (Nat.cast_nonneg (α:=ℝ) (pairs t.n p))) (t.den_pos p).le)
    apply le_of_mul_le_mul_right _ pos
    calc
      f*d = (f-r)*d+r*d := by ring
      _ ≤ t.D*(pairs t.n p:ℝ)/t.den p*(r*d)+r*d :=
          add_le_add (gain.trans (w1.symm.le.trans w2)) le_rfl
      _ = t.rate p*r*d := by unfold rate;ring
  rcases le_total (2*t.n) p with lim|lim
  · apply required
    · have hi := thomson s hf w t.top t.larger
      rw [t.top_total] at hi
      rw [show pairs t.n p=t.n by unfold pairs;omega]
      unfold d
      linarith only [hi,low]
    simpa [den,show remPairs t.n p=0 by unfold remPairs;omega,d] using low
  have both := t.estimates s w (small.trans lim)
  have all := countBoth es
  have ab := combine t.n
  apply required
  · have pick : other false es ≤ pairs t.n p ∨ other true es ≤ pairs t.n p := by
      unfold pairs;omega
    rcases pick with z|z
    · exact (both false).1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast z) t.dp.le)
    exact (both true).1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast z) t.dp.le)
  by_cases z : remPairs t.n p=0
  · simpa [den,z,d] using low
  have pick : other false es+remPairs t.n p ≤ highs false t.n ∨
      other true es+remPairs t.n p ≤ highs true t.n := by
    unfold remPairs at z ⊢
    omega
  have g (m : Bool) (v : other m es+remPairs t.n p ≤ highs m t.n) : t.den p ≤ r*d := by
    have k : (other m es:ℝ)+(remPairs t.n p:ℝ) ≤ highs m t.n := by exact_mod_cast v
    unfold den d
    linarith only [mul_le_mul_of_nonneg_left k t.dp.le,(both m).2]
  exact pick.elim (g false) (g true)

theorem graph_cap (s : t.d.Built q f r) (small : q ≤ p) :
    ratio f r ≤ t.rate p := by
  obtain ⟨hf,hr,V,a,b,u,v,es,le,g⟩ := s
  have sz := le.le.trans small
  exact ratio_le hf hr (t.direction g hf hr sz) (t.direction g.swap hr hf sz)

end
end Diode.Bands.Alternating

