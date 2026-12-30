import TiltStar
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.Floor.Semiring

/-! A single sorting permutation works for every prefix, including quotas
below one, repeated capacities, and quotas larger than the number of columns. -/
open Finset
namespace Tilt
variable {J : Type} [Fintype J]

def pref (b : ℕ → ℚ) (n : ℕ) := ∑ i ∈ range n, b i

theorem pref_zero (b : ℕ → ℚ) : pref b 0 = 0 := by simp [pref]

theorem pref_succ (b : ℕ → ℚ) (n : ℕ) : pref b (n+1) = pref b n + b n :=
  sum_range_succ b n

theorem pref_mono {b : ℕ → ℚ} (hb : ∀ i, 0 ≤ b i) : Monotone (pref b) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) fun k _ _ => hb k

theorem pref_pos {b : ℕ → ℚ} (hb : ∀ i, 0 ≤ b i) (n : ℕ) : 0 ≤ pref b n :=
  sum_nonneg fun i _ => hb i

/-- The order records the bijection to actual column labels. -/
structure Sorted (c : J → ℚ) where
  perm : Fin (Fintype.card J) ≃ J
  b : ℕ → ℚ
  linked : ∀ i : Fin (Fintype.card J), b i = c (perm i)
  pos : ∀ i, 0 ≤ b i
  desc : Antitone b

theorem sort_exists (c : J → ℚ) (hc : ∀ j, 0 ≤ c j) : Nonempty (Sorted c) := by
  let f (j : J) : ℚ ×ₗ Fin (Fintype.card J) := toLex (-c j, Fintype.equivFin J j)
  have hinj : Function.Injective f := by
    intro i j h
    exact (Fintype.equivFin J).injective (congrArg (fun x => (ofLex x).2) h)
  letI := LinearOrder.lift' f hinj
  let σ := (univ : Finset J).orderIsoOfFin (card_univ)
  let τ : (univ : Finset J) ≃ J :=
    ⟨Subtype.val,fun j => ⟨j,mem_univ j⟩,fun _ => rfl,fun _ => rfl⟩
  let π := σ.toEquiv.trans τ
  have hm {i j : Fin (Fintype.card J)} (hij : i ≤ j) : c (π j) ≤ c (π i) := by
    have h : f (π i) ≤ f (π j) := σ.monotone hij
    exact neg_le_neg_iff.mp (Prod.Lex.monotone_fst _ _ h)
  let b (i : ℕ) := if h : i < Fintype.card J then c (π ⟨i,h⟩) else 0
  have hp (i : ℕ) : 0 ≤ b i := by
    unfold b
    split
    · exact hc _
    · exact le_rfl
  refine ⟨⟨π,b,fun i => by simp [b],hp,?_⟩⟩
  intro i j hij
  by_cases hj : j < Fintype.card J
  · have hi := hij.trans_lt hj
    simp only [b, dif_pos hj, dif_pos hi]
    exact hm hij
  · simpa [b,hj] using hp i

variable {c : J → ℚ}

theorem sorted_total (B : Sorted c) (g : ℚ → ℚ) :
    total g c = ∑ i ∈ range (Fintype.card J), g (B.b i) := by
  unfold total
  rw [← Fin.sum_univ_eq_sum_range (fun i => g (B.b i))]
  rw [← Equiv.sum_comp B.perm (fun j => g (c j))]
  exact sum_congr rfl fun i _ => by rw [B.linked]

/-- Exact threshold identity at any integer k below the number of columns.
The first excluded column supplies a valid knot, also when k = 0. -/
theorem top_identity {b : ℕ → ℚ} (hb : Antitone b) {k m : ℕ} (hk : k ≤ m) :
    (k:ℚ)*b k + (∑ j ∈ range m, tail (b k) (b j)) = pref b k := by
  have hz : ∑ j ∈ range k, tail (b k) (b j) = ∑ j ∈ range m, tail (b k) (b j) := by
    refine sum_subset (range_mono hk) fun j _ hj => ?_
    exact max_eq_right (sub_nonpos.mpr (hb (le_of_not_gt (mt mem_range.mpr hj))))
  rw [← hz]
  have hp : ∑ j ∈ range k, tail (b k) (b j) = ∑ j ∈ range k, (b j - b k) := by
    refine sum_congr rfl fun j hj => ?_
    exact max_eq_left (sub_nonneg.mpr (hb (mem_range.mp hj).le))
  rw [hp,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,pref]
  ring

theorem to_integer (B : Sorted c) {q a : ℚ}
    (h : ∀ t : ℚ, 0 ≤ t → a ≤ q*t + total (tail t) c)
    {k : ℕ} (hk : q ≤ k) :
    a ≤ pref B.b (min k (Fintype.card J)) := by
  rcases le_total k (Fintype.card J) with hkm|hkm
  · rw [min_eq_left hkm,← top_identity B.desc hkm,← sorted_total B]
    exact (h _ (B.pos k)).trans (add_le_add (mul_le_mul_of_nonneg_right hk (B.pos k)) le_rfl)
  · rw [min_eq_right hkm]
    have hh := h 0 le_rfl
    rw [sorted_total B,mul_zero,zero_add] at hh
    refine hh.trans (sum_le_sum fun j _ => ?_)
    exact max_le (by simp) (B.pos j)

theorem ceiling_cost {q : ℚ} (hq : 0 ≤ q) : ((⌈q⌉₊ - 1 : ℕ) : ℚ) ≤ q := by
  by_cases he : ⌈q⌉₊ = 0
  · simpa [he] using hq
  rw [Nat.cast_sub (by omega : 1 ≤ ⌈q⌉₊),Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hq]

end Tilt
