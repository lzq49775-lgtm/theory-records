import HeatSplit
import Bias

/-!
Reindex an actual reverse-ordered HeatSplit.run in the forward stage
numbering of Bias.Branch. No additional recurrence assumptions are needed.
-/
noncomputable section
namespace Bridge
open HeatSplit Finset

/-- Unit prices, strictly positive inlet gap, and 0 < r < 1 at each stage. -/
def Heating : List Stage → ℝ → Prop
  | [], _ => True
  | s :: l, w => Heating l w ∧ (run l w).t < s.H ∧ 0 < frac s w ∧
      frac s w < 1 ∧ s.price = 1

/-- Keep only the first n stages in physical flow order. -/
private def first : List Stage → ℕ → List Stage
  | [], _ => []
  | s :: l, n => if n ≤ l.length then first l n else s :: l

private theorem start (l : List Stage) : first l 0 = [] := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [first, ih]

private theorem finish (l : List Stage) : first l l.length = l := by
  cases l <;> simp [first]

variable {l : List Stage} {w : ℝ}

private theorem advance (h : Heating l w) (i : ℕ) (hi : i < l.length) :
    ∃ s, first l (i+1) = s :: first l i ∧
      (run (first l i) w).t < s.H ∧ 0 < frac s w ∧ frac s w < 1 ∧ s.price = 1 := by
  induction l with
  | nil => simp at hi
  | cons s l ih =>
    obtain ⟨hl,hs⟩ := h
    by_cases hlt : i < l.length
    · simp only [first, if_pos hlt.le, if_pos (Nat.succ_le_of_lt hlt)]
      exact ih hl hlt
    · have he : i = l.length := by simp only [List.length_cons] at hi; omega
      subst i
      exact ⟨s, by simp [first, finish], by simpa [first, finish] using hs⟩

private def ratio (w : ℝ) : List Stage → ℝ
  | [] => 0
  | s :: _ => frac s w

/-- The i-th observation uses the state after the first i stages. -/
private def observations (h : Heating l w) : Bias.Branch l.length where
  θ i := (run (first l i) w).t
  r i := ratio w (first l i)
  a i := (run (first l i) w).a
  b i := (run (first l i) w).S - (run (first l (i-1)) w).S
  S i := (run (first l i) w).S
  feed := by simp [start, run]
  a0 := by simp [start, run]
  s0 := by simp [start, run]
  rise := by
    intro i hi
    obtain ⟨s,hs,ht,hp,_⟩ := advance h i hi
    rw [hs, run]
    exact lt_add_of_pos_right _ (mul_pos hp (sub_pos.mpr ht))
  pos := by
    intro i hi
    obtain ⟨s,hs,_,hp,_⟩ := advance h i hi
    rw [hs]
    exact hp
  below := by
    intro i hi
    obtain ⟨s,hs,_,_,hb,_⟩ := advance h i hi
    rw [hs]
    exact hb
  published := by
    intro i hi
    obtain ⟨s,hs,_⟩ := advance h i hi
    rw [hs]
    rfl
  corrected := by
    intro i hi
    obtain ⟨s,hs,_⟩ := advance h i hi
    simp only [Nat.add_sub_cancel, hs, run, step, ratio, add_sub_cancel_left]
  total := by
    intro i _
    simp only [Nat.add_sub_cancel, add_sub_cancel]

private theorem unit_total (h : Heating l w) : (run l w).C = (run l w).S := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨hl,_,_,_,hp⟩ := h
    simp only [run, step, ih hl, hp, one_mul]

private theorem sum_a (h : Heating l w) :
    (∑ i ∈ range l.length, (observations h).a (i+1)) = (run l w).P := by
  let P := fun i => (run (first l i) w).P
  calc
    _ = ∑ i ∈ range l.length, (P (i+1) - P i) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨s,hs,_,_,_,hp⟩ := advance h i (mem_range.mp hi)
      simp only [observations, P, hs, run, step, hp, one_mul, add_sub_cancel_left]
    _ = P l.length - P 0 := sum_range_sub P l.length
    _ = _ := by simp [P, finish, start, run]

private theorem sum_b (h : Heating l w) :
    (∑ i ∈ range l.length, (observations h).b (i+1)) = (run l w).C := by
  simp only [observations, Nat.add_sub_cancel, unit_total h]
  rw [sum_range_sub (fun i => (run (first l i) w).S)]
  simp [finish, start, run]

/-- Both sides of the unweighted score bound for the actual program.
At least three stages give strict inequalities on both sides. -/
theorem run_bounds (h : Heating l w) (hn : 2 ≤ l.length) :
    (run l w).C ≤ (run l w).P ∧
    2 * (run l w).P ≤ (l.length : ℝ) * (run l w).C ∧
    (3 ≤ l.length → (run l w).C < (run l w).P ∧
      2 * (run l w).P < (l.length : ℝ) * (run l w).C) := by
  have hs : (observations h).S l.length = (run l w).C := by
    simp only [observations, finish, unit_total h]
  have hu := Bias.upper_bound (observations h) l.length hn le_rfl
  rw [sum_a h, hs] at hu
  have hl : 3 ≤ l.length → (run l w).C < (run l w).P := by
    intro h3
    have hlt := Bias.weighted_bias (observations h) (fun _ => 1)
      (fun _ _ => zero_lt_one) h3
    simpa only [one_mul, sum_a h, sum_b h] using hlt
  refine ⟨?_, hu.1, fun h3 => ⟨hl h3, hu.2 h3⟩⟩
  by_cases h3 : 3 ≤ l.length
  · exact (hl h3).le
  · rw [← sum_b h, ← sum_a h]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact (Bias.first_two (observations h) i hi' (by omega)).symm.le

/-- The exact marginal score is strictly positive on a nonempty train. -/
theorem positive_score (h : Heating l w) (hn : 0 < l.length) : 0 < (run l w).C := by
  have hp : ∀ i, i ≤ l.length → 0 < i → 0 < (observations h).S i := by
    intro i
    induction i with
    | zero => intro _ hbad; exact (lt_irrefl 0 hbad).elim
    | succ i ih =>
      intro hi _
      have hm := Bias.total_increases (observations h) i hi
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · rw [hi0, (observations h).s0] at hm
        rw [hi0]
        exact hm
      · exact (ih (Nat.le_of_succ_le hi) hi0).trans hm
  simpa only [observations, finish, unit_total h] using hp l.length le_rfl hn

/-- Every finite-conductance witness from the sharpness construction
obeys exactly the stage assumptions used for the upper bound. -/
theorem flat_heating (n : ℕ) {x : ℝ} (hx : 0 < x) : Heating (flat n x) 1 := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [flat, List.replicate_succ, Heating]
    refine ⟨ih, (flat_feasible n hx).2, ?_, ?_, rfl⟩
    · dsimp [frac]
      positivity
    · dsimp [frac]
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

/-- For each n ≥ 2, n/2 is the least multiplicative constant valid
for every unit-price heating train at a positive branch rate. -/
theorem best_constant {n : ℕ} (hn : 2 ≤ n) (K : ℝ) :
    (∀ (l : List Stage) (w : ℝ), l.length = n → 0 < w → Heating l w →
      (run l w).P ≤ K * (run l w).C) ↔ (n : ℝ) / 2 ≤ K := by
  constructor
  · intro hall
    by_contra! hlt
    obtain ⟨x, hx, _, _, hbad⟩ := sharpness hn hlt
    exact (not_le.mpr hbad)
      (hall (flat n x) 1 (by simp [flat]) zero_lt_one (flat_heating n hx))
  · intro hk l w he _ h
    subst n
    have hp := positive_score h (by omega)
    linarith only [(run_bounds h hn).2.1, mul_le_mul_of_nonneg_right hk hp.le]

#print axioms run_bounds
#print axioms positive_score
#print axioms flat_heating
#print axioms best_constant
end Bridge
