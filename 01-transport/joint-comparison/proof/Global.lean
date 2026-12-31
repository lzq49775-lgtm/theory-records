import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose

/- A layer above block estimates. All variables in the block statements
   denote already charged quantities. The combinatorial hypotheses are
   documented separately. No transportation solver is imported here. -/
open Finset
namespace GlobalCost
variable {I : Type}

/-- A sharper accounting expression for the old opening comparison. -/
theorem opening (s : Finset I) (cost first event old : I → ℚ) {ρ : ℚ}
    (h : ∀ i ∈ s, cost i ≤ first i + ρ * event i + 2 * old i) :
    ∑ i ∈ s, cost i ≤ (∑ i ∈ s, first i) + ρ * (∑ i ∈ s, event i) +
        2 * (∑ i ∈ s, old i) := by
  simpa only [sum_add_distrib, ← mul_sum] using sum_le_sum h

theorem high {o f d z ρ p : ℚ}
    (h : d ≤ f) (ho : d ≤ o) (hz : 0 ≤ z)
    (hr : 1 ≤ ρ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    o ≤ f + ρ*(o-d) - p*(f-d) + ρ*p*z := by
  have h0 : 0 ≤ ρ := by linarith
  linarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ho),
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h),
    mul_nonneg (mul_nonneg h0 hp) hz]

theorem low {c o f d z E s b L Q X R ρ p : ℚ}
    (cs : c ≤ f+Q-p*X+R)
    (cq : Q ≤ s + ρ*(o-d)-L)
    (cx : f-d-ρ*z-b-L ≤ X)
    (hs : s ≤ E) (hb : b ≤ E) (hl : 0 ≤ L) (hp : 0 ≤ p) (hq : p ≤ 1) :
    c ≤ f + ρ*(o-d) - p*(f-d) + ρ*p*z + (1+p)*E + R := by
  linarith only [cs,cq,hs,mul_le_mul_of_nonneg_left cx hp,
    mul_le_mul_of_nonneg_left hb hp,mul_le_mul_of_nonneg_right hq hl]

theorem unionBlocks (s : Finset I) (C O F D Z E R : I → ℚ) (ρ p : ℚ)
    (blocks : ∀ i ∈ s, C i ≤ F i + ρ*(O i-D i) - p*(F i-D i) +
      ρ*p*Z i + (1+p)*E i + R i) :
    ∑ i ∈ s, C i ≤ (∑ i ∈ s, F i) + ρ*((∑ i ∈ s, O i)-(∑ i ∈ s, D i)) -
      p*((∑ i ∈ s, F i)-(∑ i ∈ s, D i)) + ρ*p*(∑ i ∈ s, Z i) +
      (1+p)*(∑ i ∈ s, E i) + ∑ i ∈ s, R i := by
  simpa only [sum_add_distrib,sum_sub_distrib,← mul_sum] using sum_le_sum blocks

/-- One offset whose boundary sum does not exceed the mean suffices,
    even if the actual block histories depend on the offset. -/
theorem choose (s : Finset I) (hne : s.Nonempty) (e : I → ℚ)
    {M : ℚ} (h : ∑ i ∈ s, e i ≤ s.card*M) :
    ∃ i ∈ s, e i ≤ M := by
  by_contra! hn
  have h' := sum_lt_sum_of_nonempty hne hn
  rw [sum_const,nsmul_eq_mul] at h'
  exact (not_lt.mpr h) h'

theorem hA {C F P R D Z O ξ ρ E : ℚ}
    (hc : C ≤ F+ρ*P+2*E) (he : E ≤ ξ*O)
    (hr : 1 ≤ ρ) (hP : P ≤ 2*O)
    (ho : O = F+R) (hz : Z = 2*R+D-P) :
    C ≤ O+R+D-Z+(2*(ρ-1)+2*ξ)*O := by
  linarith only [hc,he,ho,hz,mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hr)]

theorem hX {C F O D Z E R ρ p ξ t : ℚ}
    (hc : C ≤ F+ρ*(O-D)-p*(F-D)+ρ*p*Z+(1+p)*E+R)
    (he : E ≤ (1+ρ)*ξ*O) (hb : R ≤ (ρ+1)*t*O)
    (hr : 1 ≤ ρ) (hd : 0 ≤ D) (hp : 0 ≤ p) :
    C ≤ O+(1-p)*(F-D)+ρ*p*Z+((ρ-1)+(1+p)*(1+ρ)*ξ+(ρ+1)*t)*O := by
  linarith only [hc,hb,mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1+p),
    mul_nonneg (sub_nonneg.mpr hr) hd]

/-- Mesh, two profit guarantees, actual block cost and the 1:2 mixture. -/
theorem localCompetition {C F A X Y Q Q' G δ probA probX loss : ℚ}
    (ha : C ≤ F + Q' - probA + loss) (hx : C ≤ F + Q' - probX/2 + loss)
    (ca : (1-δ)*A ≤ probA) (cx : (1-δ)*X ≤ probX)
    (grid : Q' ≤ Q+δ*G) (small : loss ≤ δ*G) (hk : 0 ≤ δ)
    (hy : Y=A+X) (hy' : Y ≤ 3*G) :
    C ≤ F+Q-Y/3+3*δ*G := by
  subst Y
  linarith only [ha,hx,ca,cx,grid,small,mul_le_mul_of_nonneg_left hy' hk]

theorem newBudget {α u n d W F G δ : ℚ}
    (hd : 0 < d) (hw : n*u ≤ W*F) (hf : F ≤ G)
    (hs : 8*α*u ≤ δ*G) (hp : 48*W ≤ δ*d) (hf0 : 0 ≤ F) (hδ : 0 ≤ δ) :
    4*(α+6*n/d)*u ≤ δ*G := by
  apply le_of_mul_le_mul_right _ hd
  field_simp
  linarith only [hw,mul_le_mul_of_nonneg_right hs hd.le,
    mul_le_mul_of_nonneg_right hp hf0,
    mul_le_mul_of_nonneg_left hf (mul_nonneg hδ hd.le)]

theorem improvement {x : ℚ} (h : 0 < x) (hu : x ≤ 1/3) :
    3*x + 23*x^2/3 + 6*x^3 + 3*x^4 <
      (50*x + 45*x^2 + 6*x^3 - 3*x^4)/(3*(3+x)) := by
  rw [lt_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right hu h.le
  have h3 := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
  have h4 := mul_le_mul_of_nonneg_right hu (pow_nonneg h.le 3)
  have h5 := mul_le_mul_of_nonneg_right hu (pow_nonneg h.le 4)
  linarith

/- b is original demand, c incoming capacity, z outgoing capacity.
   In an exact completion z is also the dummy row. -/
variable {J : Type}

/-- Only locally split columns can become newly partial. -/
theorem partialStep (cols : Finset J) (b c z : J → ℚ) {old size : ℕ}
    (mono : ∀ j ∈ cols, z j ≤ c j)
    (hin : (cols.filter (fun j => 0 < c j ∧ c j < b j)).card ≤ old)
    (cut : (cols.filter (fun j => 0 < z j ∧ z j < c j)).card ≤ size) :
    (cols.filter (fun j => 0 < z j ∧ z j < b j)).card ≤ old + size := by
  classical
  refine le_trans (card_le_card ?_) (le_trans (card_union_le _ _) (Nat.add_le_add hin cut))
  intro j hj
  obtain ⟨hj, pos, lt⟩ := mem_filter.mp hj
  rcases (mono j hj).eq_or_lt with eq | split
  · exact mem_union_left _ (mem_filter.mpr ⟨hj, eq ▸ pos, eq ▸ lt⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hj, pos, split⟩)

/-- In an augmented forest no two columns share both a real row and
    the dummy. This particular four-cycle exclusion suffices. -/
theorem forestSplits (rows : Finset I) (cols : Finset J)
    (c z : J → ℚ) (x : I → J → ℚ)
    (balance : ∀ j ∈ cols, (∑ i ∈ rows, x i j) + z j = c j)
    (noBox : ∀ i ∈ rows, ∀ j ∈ cols, ∀ k ∈ cols,
      0 < z j → 0 < z k → 0 < x i j → 0 < x i k → j = k) :
    (cols.filter (fun j => 0 < z j ∧ z j < c j)).card ≤ rows.card := by
  classical
  let A := cols.filter (fun j => 0 < z j ∧ z j < c j)
  have pick : ∀ j : A, ∃ i, i ∈ rows ∧ 0 < x i j := by
    intro j
    obtain ⟨hm, _, hlt⟩ := mem_filter.mp j.property
    by_contra! h
    have hz : (∑ i ∈ rows, x i j) ≤ 0 := sum_nonpos h
    linarith only [hz, hlt, balance j hm]
  choose f hf using pick
  have inj : Function.Injective (fun j : A => (⟨f j, (hf j).1⟩ : rows)) := by
    intro j k he
    have e : f j = f k := congrArg Subtype.val he
    obtain ⟨hj, pj, _⟩ := mem_filter.mp j.property
    obtain ⟨hk, pk, _⟩ := mem_filter.mp k.property
    exact Subtype.ext (noBox (f j) (hf j).1 j hj k hk pj pk (hf j).2 (e.symm ▸ (hf k).2))
  simpa only [Fintype.card_coe, A] using Fintype.card_le_of_injective _ inj

end GlobalCost
