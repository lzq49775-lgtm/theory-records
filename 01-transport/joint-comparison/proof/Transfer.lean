import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Exact accounting for two comparison families. All units are rational.
   The realization of event multiplicities by stars is a paper lemma. -/
namespace Transfer
open Finset

def gross (v d : ℕ) : ℚ :=
  if d = 0 then if v = 1 then 2 else if v = 2 then 1 else 0 else 0

theorem row (v d : ℕ) (hv : 1 ≤ v) (hd : d ≤ v)
    (c : ℚ) (hc : c ≤ 2 * (d : ℚ)) (one : v = 1 → c ≤ 1) :
    3 - (v : ℚ) - 3 * (d : ℚ) ≤ gross v d - c := by
  unfold gross
  by_cases h : d = 0
  · subst d
    simp only [if_true, Nat.cast_zero] at *
    split_ifs with a b
    · subst v
      norm_num at *
      linarith
    · subst v
      norm_num at *
      linarith
    · have hv3 : (3 : ℚ) ≤ v := by exact_mod_cast (show 3 ≤ v by omega)
      linarith
  · rw [if_neg h]
    have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    by_cases a : v = 1
    · have := one a
      have b : d = 1 := by omega
      subst v
      subst d
      norm_num at *
      linarith
    · have hv2 : (2 : ℚ) ≤ v := by exact_mod_cast (show 2 ≤ v by omega)
      linarith

theorem ledger {I : Type} (B : Finset I) (v d : I → ℕ) (u c : I → ℚ)
    (hu : ∀ i ∈ B, 0 ≤ u i) (hv : ∀ i ∈ B, 1 ≤ v i) (hd : ∀ i ∈ B, d i ≤ v i)
    (hc : ∀ i ∈ B, c i ≤ 2 * (d i : ℚ)) (ho : ∀ i ∈ B, v i = 1 → c i ≤ 1) :
    3 * (∑ i ∈ B, u i) - (∑ i ∈ B, u i * v i) - 3 * (∑ i ∈ B, u i * d i)
    ≤ ∑ i ∈ B, u i * (gross (v i) (d i) - c i) := by
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := mul_le_mul_of_nonneg_left
    (row (v i) (d i) (hv i hi) (hd i hi) (c i) (hc i hi) (ho i hi)) (hu i hi)
  linarith only [h]

theorem intermediate {x y E L a : ℚ} (hx : x ≤ E) (hy : y ≤ L) (ha : 0 ≤ a) :
    x + y ≤ y + a + (E - max (y + a - L) 0) := by
  rcases le_total (y + a - L) 0 with h|h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

theorem mesh {K z : ℕ} {step value : ℚ} (hs : 0 < step)
    (hi : value ≤ K * step) (hprev : ((z : ℚ)-1)*step < value) :
    z ≤ K ∧ z * step < value + step := by
  constructor
  · by_contra hn
    have h : (K : ℚ) + 1 ≤ (z : ℚ) := by exact_mod_cast (show K + 1 ≤ z by omega)
    linarith [mul_le_mul_of_nonneg_right h hs.le]
  · linarith

/-- A fixed edge pays all later block heads. The local gap bound can
    be used with capped gaps, including a separation at every shift. -/
theorem heads {m : ℕ} (q δ : ℕ → ℚ) {t : ℚ}
    (ht : 0 < t) (last : 0 ≤ q m)
    (gap : ∀ j < m, t * (δ j * q (j+1)) ≤ q j - q (j+1)) :
    ∑ j ∈ range m, δ j * q (j+1) ≤ q 0 / t := by
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm, mul_sum]
  have h := sum_le_sum (s := range m) (fun j hj => gap j (mem_range.mp hj))
  have eq : ∑ j ∈ range m, (q j - q (j+1)) = q 0 - q m := by
    clear h last gap
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      ring
  linarith

/-- Local comparison, including arbitrary actual history and disappeared columns.
    U,V,D are tier-priced first, all, and repeated cells.
    S,B,E are head price times earlier distinct columns, rows and cells. -/
theorem block {F U V D L S B E Q Y C loss : ℚ}
    (hF : F ≤ U) (hL : 0 ≤ L) (hs : S ≤ E) (hb : B ≤ E)
    (hQ : Q = S + V - D - L)
    (hY : 3*U - V - 3*D - 2*(B+L) ≤ Y)
    (hC : C ≤ F + Q - Y/3 + loss) :
    C ≤ 4*V/3 + 5*E/3 + loss := by
  linarith

theorem twoChoices {C F Q A X loss : ℚ}
    (ha : C ≤ F+Q-A+loss) (hx : C ≤ F+Q-X/2+loss) :
    C ≤ F+Q-(A+X)/3+loss := by
  linarith

theorem gridOrGreedy {G C F Q A X gap : ℚ}
    (hG : C ≤ G) (hb : A + X ≤ 3*F) (hgap : 0 ≤ gap)
    (useGrid : Q ≤ G → C ≤ F + Q - (A+X)/3 + gap) :
    C ≤ F + Q - (A+X)/3 + gap := by
  rcases le_total Q G with h|h
  · exact useGrid h
  · linarith

theorem aggregate {I : Type} (s : Finset I) (C V E G : I → ℚ) {δ O ρ ξ : ℚ}
    (hp : 0 ≤ δ)
    (hB : ∀ i ∈ s, C i ≤ 4*V i/3 + 5*E i/3 + 3*δ*G i)
    (hv : ∑ i ∈ s, V i ≤ ρ*O) (he : ∑ i ∈ s, E i ≤ ξ*O)
    (hg : ∑ i ∈ s, G i ≤ (1+ρ+ξ)*O) :
    ∑ i ∈ s, C i ≤ (4*ρ/3 + 5*ξ/3 + 3*δ*(1+ρ+ξ))*O := by
  have h := sum_le_sum hB
  simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left hg hp
  linarith only [h, hv, he, hh]

def bound (t : ℚ) := 4*(1+t)/3 + 5*((1+t)*t)/3 + 3*t^2*(1+(1+t)+(1+t)*t)

theorem expansion (t : ℚ) :
    bound t = 4/3 + 3*t + 23*t^2/3 + 6*t^3 + 3*t^4 := by
  unfold bound
  ring

theorem numeric : bound (1/8192) < 1334/1000 := by
  norm_num [bound]

end Transfer
