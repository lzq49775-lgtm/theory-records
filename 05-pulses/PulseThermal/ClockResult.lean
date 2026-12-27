import PulseThermal.ClockLines

/-! Minimax design on all 190 unordered pairs of distinct ticks.
The exact radii are not assumed to be the printed affine functions.
The global finite-precision loss is at most 3e-14. -/
noncomputable section
open Set
namespace PulseThermal.Clock

def grid (i j : ℕ) : Prop := 0 < i ∧ i < j ∧ j ≤ 20
def best (e : ℝ) := min (risk 11 12 e) (min (risk 10 14 e)
  (min (risk 9 17 e) (risk 8 20 e)))
def printed (e : ℝ) := min (line1 e) (min (line2 e) (min (line3 e) (line4 e)))

variable {e : ℝ} {i j : ℕ}

theorem min4 (a b c d : ℝ) :
    min a (min b (min c d)) ≤ a ∧ min a (min b (min c d)) ≤ b ∧
    min a (min b (min c d)) ≤ c ∧ min a (min b (min c d)) ≤ d :=
  ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩

theorem one4 (a b c d : ℝ) : let m := min a (min b (min c d))
    m = a ∨ m = b ∨ m = c ∨ m = d := by
  dsimp
  rcases min_choice a (min b (min c d)) with h|h
  · exact Or.inl h
  rw [h]
  rcases min_choice b (min c d) with g|g
  · exact Or.inr (Or.inl g)
  rw [g]
  exact Or.inr (Or.inr (min_choice _ _))

theorem lines (e : ℝ) : printed e ≤ line1 e ∧ printed e ≤ line2 e ∧
    printed e ≤ line3 e ∧ printed e ≤ line4 e := min4 _ _ _ _

theorem minima (e : ℝ) : best e ≤ risk 11 12 e ∧ best e ≤ risk 10 14 e ∧
    best e ≤ risk 9 17 e ∧ best e ≤ risk 8 20 e := min4 _ _ _ _

theorem close (he : e ∈ Icc (0:ℝ) 0.01) :
    printed e-slack ≤ best e ∧ best e ≤ printed e := by
  obtain ⟨x,y,z,w⟩ := lines e
  obtain ⟨a,b,c,d⟩ := minima e
  constructor
  · refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · rcases le_total e 0.004 with h|h
      · exact (sub_le_sub_right x slack).trans (lower1 ⟨he.1,h⟩)
      have hr := (lower1 ⟨by norm_num,le_rfl⟩).trans (mono _ _ (by norm_num) h)
      unfold line1 slack at hr
      unfold line4 at w
      unfold slack
      linarith only [he.2,w,hr]
    · exact (sub_le_sub_right y slack).trans (lower2 he)
    · exact (sub_le_sub_right z slack).trans (lower3 he)
    · exact (sub_le_sub_right w slack).trans (lower4 he)
  exact le_min (a.trans (upper1 he.1)) (le_min (b.trans (upper2 he.1))
    (le_min (c.trans (upper3 he.1)) (d.trans (upper4 he.1))))

theorem exclude_fast (he : e ∈ Icc (0:ℝ) 0.01)
    (h : val 1800000000000000 ≤ risk i j 0)
    (g : val 19500000000000000 ≤ risk i j (val 10000000000000000)) :
    best e < risk i j e := by
  norm_num [val,S] at h g
  have hl : (0.0018:ℝ) ≤ risk i j 0 := by norm_num; exact h
  have hr : (0.0018:ℝ)+1.77*0.01 ≤ risk i j 0.01 := by norm_num; exact g
  have ht := interpolate (by norm_num) he hl hr
  refine lt_of_le_of_lt (close he).2 (lt_of_lt_of_le ?_ ht)
  rcases le_total e 0.0005 with hg|hg
  · refine lt_of_le_of_lt (lines e).2.1 ?_
    unfold line2
    linarith only [hg]
  · refine lt_of_le_of_lt (lines e).2.2.1 ?_
    unfold line3
    linarith only [hg]

theorem exclude_slow (he : e ∈ Icc (0:ℝ) 0.01)
    (h : val 2450000000000000 ≤ risk i j 0)
    (g : val 12946000000000000 ≤ risk i j (val 10000000000000000)) :
    best e < risk i j e := by
  norm_num [val,S] at h g
  have hl : (0.00245:ℝ) ≤ risk i j 0 := by norm_num; exact h
  have hr : (0.00245:ℝ)+1.0496*0.01 ≤ risk i j 0.01 := by norm_num; exact g
  have ht := interpolate (by norm_num) he hl hr
  refine lt_of_le_of_lt (close he).2 (lt_of_lt_of_le ?_ ht)
  rcases le_total e 0.0091 with hg|hg
  · refine lt_of_le_of_lt (lines e).2.2.1 ?_
    unfold line3
    linarith only [hg]
  · refine lt_of_le_of_lt (lines e).2.2.2 ?_
    unfold line4
    linarith only [hg]

theorem best_le (he : e ∈ Icc (0:ℝ) 0.01) (h : grid i j) : best e ≤ risk i j e := by
  obtain ⟨a,b,c,d⟩ := minima e
  cases screened h.1 h.2.1 h.2.2 with
  | firstPair => exact a
  | secondPair => exact b
  | thirdPair => exact c
  | fourthPair => exact d
  | fast ha hb => exact (exclude_fast he ha hb).le
  | slow ha hb => exact (exclude_slow he ha hb).le

theorem achieved (he : e ∈ Icc (0:ℝ) 0.01) :
    ∃ i j, grid i j ∧ ∃ f, safe i j e (best e) f := by
  have h : best e = risk 11 12 e ∨ best e = risk 10 14 e ∨
      best e = risk 9 17 e ∨ best e = risk 8 20 e := one4 _ _ _ _
  rcases h with h|h|h|h
  · exact ⟨11,12,by norm_num [grid],(minimax he.1).mpr h.ge⟩
  · exact ⟨10,14,by norm_num [grid],(minimax he.1).mpr h.ge⟩
  · exact ⟨9,17,by norm_num [grid],(minimax he.1).mpr h.ge⟩
  · exact ⟨8,20,by norm_num [grid],(minimax he.1).mpr h.ge⟩

theorem global (he : e ∈ Icc (0:ℝ) 0.01) :
    (∃ i j, grid i j ∧ ∃ f, safe i j e (best e) f) ∧
    (∀ i j, grid i j → ∀ r f, safe i j e r f → best e ≤ r) ∧
    (∃ i j, grid i j ∧ ∃ a b c, safe i j e (printed e) (rule a b c)) ∧
    printed e-0.00000000000003 ≤ best e ∧ best e ≤ printed e := by
  refine ⟨achieved he,fun _ _ h _ _ hf => (best_le he h).trans (hf.bound he.1),?_,close he⟩
  have h : printed e = line1 e ∨ printed e = line2 e ∨ printed e = line3 e ∨
      printed e = line4 e := one4 _ _ _ _
  rcases h with h|h|h|h
  · rw [h]
    exact ⟨11,12,by norm_num [grid],_,_,_,rule1 e⟩
  · rw [h]
    exact ⟨10,14,by norm_num [grid],_,_,_,rule2 e⟩
  · rw [h]
    exact ⟨9,17,by norm_num [grid],_,_,_,rule3 e⟩
  · rw [h]
    exact ⟨8,20,by norm_num [grid],_,_,_,rule4 e⟩

end PulseThermal.Clock
