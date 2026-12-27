import Staircase

/-! A pair of material-dependent potentials rules out an improvement
from an odd extra rod in a series-parallel design. -/
namespace Diode.Bands.Short
noncomputable section
open Pattern
variable {n i : ℕ} (h : 0 < n) {x X y Y : ℝ}
include h

def skew (x : ℝ) := (halfFamily n h).table.K true x-(halfFamily n h).table.K false x

theorem firstSkew (a : 0 ≤ x) (b : x ≤ (halfFamily n h).A) :
    skew h x=0 := by
  rw [first_width h] at b
  have u := base h true a b
  have v := base h false a b
  have e : (halfFamily n h).table.K true 0=(halfFamily n h).table.K false 0 := by
    have w (m : Bool) : (halfFamily n h).table.K m 0=0 := by
      let d := (halfFamily n h).table
      have z : ∀ i : ℕ, lines d.T (d.k m) i 0=0 := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih =>
          have hi : 0 ≤ d.T i := d.zero.ge.trans (d.ordered.monotone (Nat.zero_le i))
          rw [lines,min_eq_left hi,max_eq_right (sub_nonpos.mpr hi),ih,mul_zero,add_zero]
      exact z _
    rw [w,w]
  unfold skew
  linarith only [e,u,v]

theorem skew_at (b : i ≤ n) :
    skew h ((halfFamily n h).start i)=if bit i then 0 else 72/5 := by
  induction i with
  | zero =>
    have z : (halfFamily n h).start 0=(halfFamily n h).A := by simp [start]
    rw [z,firstSkew h (halfFamily n h).Ap.le le_rfl]
    rfl
  | succ i ih =>
    have w := ih (by omega)
    have g : bit (i+1)= !(bit i) := by
      have ne : bit i ≠ bit (i+1) := by simp only [bit,ne_eq,decide_eq_decide];omega
      cases a : bit i <;> cases b : bit (i+1) <;> simp_all
    have u := outer h true b
    have v := outer h false b
    rw [g] at u v ⊢
    unfold skew at *
    cases t : bit i <;> simp [t] at w u v ⊢ <;> linarith only [w,u,v]

theorem skew_range (a : 0 ≤ x) (b : i ≤ n) (u : x ≤ (halfFamily n h).start i) :
    0 ≤ skew h x ∧ skew h x ≤ 72/5 := by
  induction i with
  | zero =>
    have r : x ≤ (halfFamily n h).A := by simpa [start] using u
    rw [firstSkew h a r];norm_num
  | succ i ih =>
    let s := halfFamily n h
    rcases le_or_gt x (s.start i) with o|o
    · exact ih (by omega) o
    have e := skew_at h (show i ≤ n by omega)
    have eq (m : Bool) : s.table.K m x-s.table.K m (s.start i)=
        (if m=bit (i+1) then 1/(5:ℝ) else 5)*(x-s.start i) := by
      have t : s.table.K m x-s.table.K m (s.start i)=
          s.table.k m (i+1)*(x-s.start i) :=
        s.table.cell m (i:=i+1) (Nat.succ_lt_succ b) le_rfl (o.le.trans u) o.le u
      rw [t]
      simp only [s,halfFamily,Pattern.table,Pattern.amp,Nat.succ_ne_zero,if_false]
      norm_num
    have l := eq true
    have r := eq false
    have g : bit (i+1)= !(bit i) := by
      have ne : bit i ≠ bit (i+1) := by simp only [bit,ne_eq,decide_eq_decide];omega
      cases a : bit i <;> cases b : bit (i+1) <;> simp_all
    rw [g] at l r
    have p := next_width h i
    change x ≤ s.start (i+1) at u
    change s.start (i+1)-s.start i=3 at p
    unfold skew at e ⊢
    cases t : bit i <;> simp [t] at l r e <;> constructor <;> linarith only [l,r,e,p,u,o]

theorem skew_sum (a : 0 ≤ x) (b : x ≤ (halfFamily n h).table.L)
    (c : 0 ≤ y) (d : y ≤ (halfFamily n h).table.L)
    (e : ¬((halfFamily n h).A ≤ x ∧ (halfFamily n h).A ≤ y)) :
    0 ≤ skew h x+skew h y ∧ skew h x+skew h y ≤ 72/5 := by
  have E : (halfFamily n h).start n=(halfFamily n h).table.L := (halfFamily n h).endStart
  rw [← E] at b d
  rcases le_or_gt x (halfFamily n h).A with t|t
  · rw [firstSkew h a t,zero_add]
    exact skew_range h c le_rfl d
  have v : y ≤ (halfFamily n h).A := le_of_not_gt (fun q => e ⟨t.le,q.le⟩)
  rw [firstSkew h c v,add_zero]
  exact skew_range h a le_rfl b

end
end Diode.Bands.Short

