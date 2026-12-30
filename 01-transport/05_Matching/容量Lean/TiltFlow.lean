import TiltTop

/-! A simultaneous northwest-corner fill by cumulative intersections. -/
open Finset
namespace Tilt

def grid (a b : ℕ → ℚ) (i j : ℕ) := min (pref a i) (pref b j)

def flow (a b : ℕ → ℚ) (i j : ℕ) :=
  (grid a b (i+1) (j+1) - grid a b i (j+1)) - (grid a b (i+1) j - grid a b i j)

def used (a b : ℕ → ℚ) (m i : ℕ) := (range m).filter fun j => 0 < flow a b i j

def cuts (a b : ℕ → ℚ) (m r : ℕ) :=
  (range m).filter fun j => 0 < pref b j ∧ pref b j < pref a r

def extras (a b : ℕ → ℚ) (m r : ℕ) :=
  ∑ i ∈ range r, ((used a b m i).card - 1)

variable {a b : ℕ → ℚ} {m n i j r k : ℕ}

theorem flow_sym (a b : ℕ → ℚ) (i j : ℕ) : flow a b i j = flow b a j i := by
  unfold flow grid
  simp only [min_comm (pref b _) (pref a _)]
  ring

theorem row_sum (ha : ∀ i, 0 ≤ a i) (b : ℕ → ℚ) (m i : ℕ) :
    ∑ j ∈ range m, flow a b i j = grid a b (i+1) m - grid a b i m := by
  unfold flow
  rw [sum_range_sub (fun j => grid a b (i+1) j - grid a b i j)]
  simp only [grid,pref_zero,min_eq_right (pref_pos ha _),sub_zero]

theorem col_sum (hb : ∀ i, 0 ≤ b i) (a : ℕ → ℚ) (n j : ℕ) :
    ∑ i ∈ range n, flow a b i j = grid b a (j+1) n - grid b a j n := by
  simp_rw [flow_sym a b]
  exact row_sum hb a n j

theorem window_nonneg {x y s t : ℚ} (hxy : x ≤ y) (hst : s ≤ t) :
    0 ≤ (min y t - min x t) - (min y s - min x s) := by
  rcases le_total s x with h|h
  · rw [min_eq_right h,min_eq_right (h.trans hxy),sub_self,sub_zero]
    exact sub_nonneg.mpr (min_le_min_right _ hxy)
  · rw [min_eq_left h,min_eq_left (h.trans hst)]
    linarith [min_le_min_left y hst]

theorem flow_nonneg (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i j : ℕ) :
    0 ≤ flow a b i j :=
  window_nonneg (pref_mono ha (Nat.le_succ i)) (pref_mono hb (Nat.le_succ j))

theorem row_exact (ha : ∀ i, 0 ≤ a i) (hn : pref a n ≤ pref b m) (hi : i < n) :
    ∑ j ∈ range m, flow a b i j = a i := by
  rw [row_sum ha,grid,grid,min_eq_left ((pref_mono ha hi).trans hn),
    min_eq_left ((pref_mono ha hi.le).trans hn),pref_succ]
  ring

theorem col_capacity (hb : ∀ i, 0 ≤ b i) (a : ℕ → ℚ) (n j : ℕ) :
    ∑ i ∈ range n, flow a b i j ≤ b j := by
  rw [col_sum hb,grid,grid,pref_succ]
  rcases le_total (pref b j) (pref a n) with h|h
  · rw [min_eq_left h]
    linarith [min_le_left (pref b j + b j) (pref a n)]
  · rw [min_eq_right h,min_eq_right (show pref a n ≤ pref b j + b j by linarith [hb j])]
    linarith [hb j]

theorem crossed (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hf : 0 < flow a b i j) :
    pref a i < pref b (j+1) ∧ pref b j < pref a (i+1) := by
  have hai := pref_mono ha (Nat.le_succ i)
  have hbj := pref_mono hb (Nat.le_succ j)
  unfold flow grid at hf
  constructor
  · apply lt_of_not_ge
    intro h
    rw [min_eq_right h,min_eq_right (h.trans hai),min_eq_right (hbj.trans h),
      min_eq_right (hbj.trans (h.trans hai))] at hf
    linarith
  · apply lt_of_not_ge
    intro h
    rw [min_eq_left h,min_eq_left (hai.trans h),min_eq_left (h.trans hbj),
      min_eq_left (hai.trans (h.trans hbj))] at hf
    linarith

theorem prefix_used (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hk : pref a r ≤ pref b k) (hi : i < r) (hf : 0 < flow a b i j) : j < k := by
  apply lt_of_not_ge
  intro h
  exact not_le_of_gt (crossed ha hb hf).2 (((pref_mono ha hi).trans hk).trans (pref_mono hb h))

/-- Every touched column except the first in a row contributes a different
internal boundary between the two row endpoints. -/
theorem one_row (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (m i : ℕ) :
    (used a b m i).card - 1 ≤ (cuts a b m (i+1) \ cuts a b m i).card := by
  by_cases h : (used a b m i).Nonempty
  · let k := (used a b m i).min' h
    have hk : k ∈ used a b m i := min'_mem _ _
    have hlow := (crossed ha hb (mem_filter.mp hk).2).1
    rw [← card_erase_of_mem hk]
    apply card_le_card
    intro j hj
    obtain ⟨hjk,hj⟩ := mem_erase.mp hj
    have hkj : k < j := lt_of_le_of_ne (min'_le _ _ hj) (Ne.symm hjk)
    have hp := hlow.trans_le (pref_mono hb hkj)
    obtain ⟨hjm,hf⟩ := mem_filter.mp hj
    have hh := (crossed ha hb hf).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hjm,(pref_pos ha _).trans_lt hp,hh⟩,
      fun he => not_le_of_gt hp (mem_filter.mp he).2.2.le⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem extras_cuts (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (m r : ℕ) :
    extras a b m r ≤ (cuts a b m r).card := by
  induction r with
  | zero => simp [extras]
  | succ r ih =>
    have hs : cuts a b m r ⊆ cuts a b m (r+1) := by
      intro j hj
      obtain ⟨hjm,hp,hj'⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hjm,hp,hj'.trans_le (pref_mono ha (Nat.le_succ r))⟩
    have hh := one_row ha hb m r
    rw [card_sdiff hs] at hh
    have hc := card_le_card hs
    unfold extras at ih ⊢
    rw [sum_range_succ]
    omega

theorem internal_count (hb : ∀ i, 0 ≤ b i) (hk : pref a r ≤ pref b k) (m : ℕ) :
    (cuts a b m r).card ≤ k - 1 := by
  have hs : cuts a b m r ⊆ (range k).erase 0 := by
    intro j hj
    obtain ⟨_,hpos,hj'⟩ := mem_filter.mp hj
    have hne : j ≠ 0 := by
      intro h
      rw [h,pref_zero] at hpos
      exact lt_irrefl _ hpos
    exact mem_erase.mpr ⟨hne,mem_range.mpr (lt_of_not_ge fun h =>
      not_le_of_gt hj' (hk.trans (pref_mono hb h)))⟩
  have hh := card_le_card hs
  by_cases h : k = 0
  · simpa [h] using hh
  · rw [card_erase_of_mem (mem_range.mpr (Nat.pos_of_ne_zero h)),card_range] at hh
    exact hh

theorem extra_limit (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hk : pref a r ≤ pref b (min k m)) : extras a b m r ≤ k - 1 :=
  (extras_cuts ha hb m r).trans ((internal_count hb hk m).trans
    (Nat.sub_le_sub_right (min_le_left k m) 1))

end Tilt
