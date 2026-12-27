import Network

/-!
A different library with just two distinct materials. Their conductivities
on intervals of widths 3, 8, 1 are (1,1,1) and (16,1,160).
Material.C duplicates A and is not used by the construction.
-/
namespace Diode.TwoLaws
noncomputable section
open Material

def D (x : ℝ) := x + 15 * (x - hp 3 x) + 159 * hp 11 x

def K : Material → ℝ → ℝ
  | A, x => x
  | B, x => D x
  | C, x => x

private theorem cap {x y : ℝ} (h : x ≤ y) : x - hp 3 x ≤ y - hp 3 y := by
  rcases le_total y 3 with t|t
  · rw [hp_low t, hp_low (h.trans t)]; linarith
  · rw [hp_high t]
    have : x - 3 ≤ hp 3 x := le_max_left _ _
    linarith

theorem strictK (m : Material) : StrictMono (K m) := by
  intro x y h
  cases m with
  | A => exact h
  | C => exact h
  | B =>
    simp only [K, D]
    linarith only [h, cap h.le, hp_mono 11 h.le]

def vbar (x : ℝ) :=
  if x ≤ 11 then 12 - x/3 else
  if x ≤ 111/10 then 160/3 * (12-x) - 45 else 10/3 * (12-x)

private theorem forms (x : ℝ) :
    x + 3 * vbar x = 36 - 9 * hp 11 x - 150 * ramp 11 (111/10) x ∧
    D x + 3 * D (vbar x) = 648 - 144 * (x - hp 3 x) := by
  unfold D ramp
  rcases le_total x 3 with t|t
  · have h : x ≤ 11 := by linarith
    have u : 11 ≤ vbar x := by rw [vbar, if_pos h]; linarith
    rw [hp_low t, hp_low h, hp_low (show x ≤ 111/10 by linarith),
      hp_high u, hp_high (show 3 ≤ vbar x by linarith), vbar, if_pos h]
    constructor <;> ring
  rcases le_or_gt x 11 with h|h
  · have u : 3 ≤ vbar x := by rw [vbar, if_pos h]; linarith
    have w : vbar x ≤ 11 := by rw [vbar, if_pos h]; linarith
    rw [hp_high t, hp_low h, hp_low (show x ≤ 111/10 by linarith),
      hp_low w, hp_high u, vbar, if_pos h]
    constructor <;> ring
  rcases le_or_gt x (111/10) with j|j
  · have u : 3 ≤ vbar x := by rw [vbar, if_neg (not_le.mpr h), if_pos j]; linarith
    have w : vbar x ≤ 11 := by rw [vbar, if_neg (not_le.mpr h), if_pos j]; linarith
    rw [hp_high t, hp_high h.le, hp_low j, hp_low w, hp_high u,
      vbar, if_neg (not_le.mpr h), if_pos j]
    constructor <;> ring
  · have w : vbar x ≤ 3 := by rw [vbar, if_neg (not_le.mpr h), if_neg (not_le.mpr j)]; linarith
    rw [hp_high t, hp_high h.le, hp_high j.le, hp_low w,
      hp_low (show vbar x ≤ 11 by linarith), vbar, if_neg (not_le.mpr h), if_neg (not_le.mpr j)]
    constructor <;> ring

theorem barrier (m : Material) :
    Antitone (fun x => K m x + 3 * K m (vbar x)) := by
  intro x y h
  have a : y + 3 * vbar y ≤ x + 3 * vbar x := by
    rw [(forms x).1, (forms y).1]
    linarith only [hp_mono 11 h, ramp_mono (show (11:ℝ) ≤ 111/10 by norm_num) h]
  cases m with
  | A => exact a
  | C => exact a
  | B =>
    simp only [K, (forms x).2, (forms y).2]
    linarith only [cap h]

theorem sp_max {f r : ℝ} (h : SP K 0 12 12 0 f r) : f ≤ 3*r := by
  apply h.compare strictK (by norm_num) vbar barrier <;> norm_num [vbar]

theorem sp_exact : SP K 0 12 12 0 3 1 := by
  apply SP.series (t := 11) (z := 25/3)
  · convert SP.link (K := K) A (3/11) (by norm_num) 0 11 12 (25/3) using 1 <;>
      norm_num [K]
  · convert SP.link (K := K) B (3/160) (by norm_num) 11 12 (25/3) 0 using 1 <;>
      norm_num [K, D, hp, max_def]

inductive Node where
  | l | p | m | s | t | j | h
open Node

def u : Node → ℝ
  | l => 0
  | p => 3/2
  | m => 11
  | s => 23/10
  | t => 3
  | j => 11
  | h => 12

def v : Node → ℝ
  | l => 12
  | p => 45/4
  | m => 11
  | s => 11
  | t => 15/2
  | j => 5
  | h => 0

def edges : List (Bond Node) :=
  [⟨l,p,A,380,190⟩, ⟨l,m,A,264,24⟩, ⟨p,m,B,76,95⟩,
   ⟨p,s,A,304,95⟩, ⟨s,t,B,304,95⟩, ⟨t,j,A,304,95⟩,
   ⟨j,h,B,304,95⟩, ⟨m,h,B,340,119⟩]

theorem checked : Device K 12 l h u v edges 644 214 := by
  constructor
  · norm_num [u, v]
  · intro z; cases z <;> norm_num [u, v]
  · intro e he
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply Bond.of_cross <;> norm_num [u, v, K, D, hp, max_def]
  · intro φ; simp only [edges, action]; ring
  · intro φ; simp only [edges, action]; ring

theorem separation : (∀ e ∈ edges, e.m = A ∨ e.m = B) ∧
    (∃ f r, Device K 12 l h u v edges f r ∧
      0 < r ∧ f / r = 322 / 107 ∧ 3 < f / r ∧ ¬ SP K 0 12 12 0 f r) := by
  constructor
  · simp [edges]
  · refine ⟨644, 214, checked, by norm_num, by norm_num, by norm_num, ?_⟩
    intro bad
    have := sp_max bad
    norm_num at this

end
end Diode.TwoLaws

