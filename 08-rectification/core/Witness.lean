import Network
import Barrier

/-! Exact witnesses. On each bond the *same* positive conductance multiplier
must work for both current directions, with weak balance at every vertex. -/

namespace Diode
noncomputable section

set_option maxHeartbeats 3500000

namespace Fan

inductive Node where
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7
open Node Material

def u : Node → ℝ
  | v0 => 0 / 16100
  | v1 => 186760 / 16100
  | v2 => 241500 / 16100
  | v3 => 258405 / 16100
  | v4 => 259854 / 16100
  | v5 => 261625 / 16100
  | v6 => 314600 / 16100
  | v7 => 338100 / 16100

def v : Node → ℝ
  | v0 => 338100 / 16100
  | v1 => 279496 / 16100
  | v2 => 278047 / 16100
  | v3 => 276598 / 16100
  | v4 => 275149 / 16100
  | v5 => 273700 / 16100
  | v6 => 257600 / 16100
  | v7 => 0 / 16100

def edges : List (Bond Node) :=
  [⟨v0, v1, A, 5668476857096090, 1778728944812911⟩,
   ⟨v1, v6, A, 5137987135286420, 880016945511823⟩,
   ⟨v6, v7, C, 5137987135286420, 880016945511823⟩,
   ⟨v1, v2, C, 530489721809670, 898711999301088⟩,
   ⟨v0, v2, B, 152466197184000, 37913261033088⟩,
   ⟨v2, v3, C, 682955918993670, 936625260334176⟩,
   ⟨v0, v3, B, 316674340295040, 63004998954534⟩,
   ⟨v3, v4, C, 999630259288710, 999630259288710⟩,
   ⟨v0, v4, B, 274742842832640, 43038642446940⟩,
   ⟨v4, v5, C, 1274373102121350, 1042668901735650⟩,
   ⟨v0, v5, B, 5119559475188800, 639944934398600⟩,
   ⟨v5, v7, C, 6393932577310150, 1682613836134250⟩]

theorem checked : Device critical 21 v0 v7 u v edges 11531919712596570 2562630781646073 := by
  constructor
  · norm_num [u, v]
  · intro z; cases z <;> norm_num [u, v]
  · intro e he
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply Bond.of_cross <;> norm_num [u, v, critical, law, ramp, hp, max_def]
  · intro φ; simp only [edges, action]; ring
  · intro φ; simp only [edges, action]; ring

theorem outperforms : ∃ f r, Device critical 21 v0 v7 u v edges f r ∧
    0 < r ∧ 9 / 2 < f / r ∧ ¬ SP critical 0 21 21 0 f r := by
  refine ⟨11531919712596570, 2562630781646073, checked, by norm_num, by norm_num, ?_⟩
  intro bad
  have h := critical_sp bad
  norm_num at h

end Fan

namespace Bridge

inductive Node where
  | v0 | v1 | v2 | v3 | v4
open Node Material

def u : Node → ℝ
  | v0 => 0 / 110400
  | v1 => 1288000 / 110400
  | v2 => 1792275 / 110400
  | v3 => 2158400 / 110400
  | v4 => 2318400 / 110400

def v : Node → ℝ
  | v0 => 2318400 / 110400
  | v1 => 1916544 / 110400
  | v2 => 1876800 / 110400
  | v3 => 1766400 / 110400
  | v4 => 0 / 110400

def edges : List (Bond Node) :=
  [⟨v0, v1, A, 1477875, 461097⟩,
   ⟨v1, v3, A, 1275600, 220041⟩,
   ⟨v3, v4, C, 1275600, 220041⟩,
   ⟨v1, v2, C, 202275, 241056⟩,
   ⟨v0, v2, B, 1410748, 182032⟩,
   ⟨v2, v4, C, 1613023, 423088⟩]

theorem checked : Device critical 21 v0 v4 u v edges 2888623 643129 := by
  constructor
  · norm_num [u, v]
  · intro z; cases z <;> norm_num [u, v]
  · intro e he
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply Bond.of_cross <;> norm_num [u, v, critical, law, ramp, hp, max_def]
  · intro φ; simp only [edges, action]; ring
  · intro φ; simp only [edges, action]; ring

theorem outperforms : ∃ f r, Device critical 21 v0 v4 u v edges f r ∧
    0 < r ∧ 449 / 100 < f / r ∧ ¬ SP critical 0 21 21 0 f r := by
  refine ⟨2888623, 643129, checked, by norm_num, by norm_num, ?_⟩
  intro bad
  have h := critical_sp bad
  norm_num at h

end Bridge

namespace EqualBridge

inductive Node where
  | v0 | v1 | v2 | v3 | v4
open Node Material

def u : Node → ℝ
  | v0 => 0 / 38080
  | v1 => 22848 / 38080
  | v2 => 38913 / 38080
  | v3 => 112960 / 38080
  | v4 => 114240 / 38080

def v : Node → ℝ
  | v0 => 114240 / 38080
  | v1 => 79968 / 38080
  | v2 => 76160 / 38080
  | v3 => 38080 / 38080
  | v4 => 0 / 38080

def edges : List (Bond Node) :=
  [⟨v0, v1, A, 697858, 1046787⟩,
   ⟨v1, v3, A, 464128, 215747⟩,
   ⟨v3, v4, C, 464128, 215747⟩,
   ⟨v1, v2, C, 233730, 831040⟩,
   ⟨v0, v2, B, 7348344, 3061810⟩,
   ⟨v2, v4, C, 7582074, 3892850⟩]

theorem checked : Device equalBands 3 v0 v4 u v edges 8046202 4108597 := by
  constructor
  · norm_num [u, v]
  · intro z; cases z <;> norm_num [u, v]
  · intro e he
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply Bond.of_cross <;> norm_num [u, v, equalBands, law, ramp, hp, max_def]
  · intro φ; simp only [edges, action]; ring
  · intro φ; simp only [edges, action]; ring

theorem outperforms : ∃ f r, Device equalBands 3 v0 v4 u v edges f r ∧
    0 < r ∧ 19583 / 10000 < f / r ∧ ¬ SP equalBands 0 3 3 0 f r := by
  refine ⟨8046202, 4108597, checked, by norm_num, by norm_num, ?_⟩
  intro bad
  have h := equal_sp bad
  norm_num at h

end EqualBridge

end
end Diode
