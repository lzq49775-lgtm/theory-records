import Alternating
import Labels
import Spacing
import Thomson

/-! A common lower primitive controls the entire gap, even if the
conductivities vary continuously within each band. -/
namespace Diode.Bands.Alternating
noncomputable section
open Pattern Response Wide
variable (s : Alternating) {x y : ℝ} {i : ℕ}

theorem band_range (m : Bool) (hi : i < s.n) (a : s.cut i ≤ x) (b : x ≤ s.cut (i+1)) :
    s.D*(highs m i:ℝ) ≤ s.d.K m x - s.floorK x ∧
    s.d.K m x - s.floorK x ≤ s.D*(highs m (i+1):ℝ) := by
  have z := (s.inc.monotone hi).trans_eq s.finish
  have l := s.below m _ _ (s.cut_pos _).le a (b.trans z)
  have r := s.below m _ _ ((s.cut_pos _).le.trans a) b z
  rw [s.atCut _ hi.le,s.coordinate m hi.le] at l
  rw [s.atCut _ hi,s.coordinate m hi] at r
  constructor <;> linarith only [l,r]

theorem span (a : 0 ≤ x) (b : i ≤ s.n) (u : x ≤ s.cut i) :
    0 ≤ s.diff x ∧ s.diff x ≤ s.D := by
  induction i with
  | zero =>
    rw [s.start] at u
    rw [diff,s.common _ _ a u,s.common _ _ a u,sub_self]
    exact ⟨le_rfl,s.dp.le⟩
  | succ i ih =>
    rcases le_total x (s.cut i) with o|o
    · exact ih (by omega) o
    have left := s.band_range false b o u
    have right := s.band_range true b o u
    have p : highs false (i+1)=highs true i := rfl
    have q : highs true (i+1)=highs false i+1 := by simp [highs];omega
    rw [p] at left
    rw [q,Nat.cast_add,Nat.cast_one] at right
    unfold diff
    constructor <;> linarith only [left.1,left.2,right.1,right.2]

theorem bound (a : 0 ≤ x) (b : x ≤ s.d.L) :
    0 ≤ s.diff x ∧ s.diff x ≤ s.D :=
  s.span a le_rfl (b.trans_eq s.finish.symm)

theorem upper_active (a : 0 ≤ x) (b : x ≤ s.d.L) (c : 0 ≤ y) (d : y ≤ s.d.L)
    (small : s.mid x+s.mid y < 2*s.A) :
    0 ≤ s.diff x+s.diff y ∧ s.diff x+s.diff y ≤ s.D := by
  have common {z : ℝ} (l : 0 ≤ z) (r : z ≤ s.A) : s.diff z=0 := by
    rw [diff,s.common _ _ l r,s.common _ _ l r,sub_self]
  have high {z : ℝ} (l : s.A ≤ z) : s.A ≤ s.mid z := by
    have each (m : Bool) : s.A ≤ s.d.K m z := by
      have g := (s.d.strict m).monotone l
      rwa [s.common _ _ s.ap.le le_rfl] at g
    unfold mid
    linarith only [each true,each false]
  rcases le_or_gt x s.A with p|p
  · rw [common a p,zero_add];exact s.bound c d
  have q : y ≤ s.A := by
    by_contra bad
    linarith only [high p.le,high (not_le.mp bad).le,small]
  rw [common c q,add_zero]
  exact s.bound a b

end
end Diode.Bands.Alternating

