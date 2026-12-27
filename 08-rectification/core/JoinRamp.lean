import Quintic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Derivative rules at both shoulders of a saturated polynomial. -/
namespace Diode.Bands.Quintic
noncomputable section
open Set Filter Topology

def splice (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if x ≤ a then f x else g x

theorem glue {f g p q : ℝ → ℝ} {a : ℝ}
    (df : ∀ x, HasDerivAt f (p x) x) (dg : ∀ x, HasDerivAt g (q x) x)
    (v : f a=g a) (m : p a=q a) (x : ℝ) :
    HasDerivAt (splice a f g) (splice a p q x) x := by
  rcases lt_trichotomy x a with l|l|l
  · rw [show splice a p q x=p x from if_pos l.le]
    apply (df x).congr_of_eventuallyEq
    filter_upwards [Iic_mem_nhds l] with y z
    exact if_pos (show y ≤ a from z)
  · subst x
    rw [show splice a p q a=p a from if_pos le_rfl]
    have s : HasDerivWithinAt (splice a f g) (p a) (Iic a) a :=
      (df a).hasDerivWithinAt.congr_of_mem
        (fun y z => if_pos (show y ≤ a from z)) (mem_Iic.mpr le_rfl)
    have t : HasDerivWithinAt (splice a f g) (p a) (Ici a) a := by
      rw [m]
      apply (dg a).hasDerivWithinAt.congr_of_mem _ (mem_Ici.mpr le_rfl)
      intro y hy
      rcases (mem_Ici.mp hy).eq_or_lt with z|z
      · subst y;simpa [splice] using v
      exact if_neg (not_le.mpr z)
    have u := s.union t
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at u
  rw [show splice a p q x=q x from if_neg (not_le.mpr l)]
  apply (dg x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds l] with y z
  exact if_neg (not_le.mpr (show a < y from z))

theorem clipped {f p : ℝ → ℝ} (df : ∀ x, HasDerivAt f (p x) x)
    (z : p 0=0) (o : p 1=0) (x : ℝ) :
    HasDerivAt (fun y => f (clamp y)) (p (clamp x)) x := by
  let g := splice 0 (fun _ => f 0) f
  let q := splice 0 (fun _ => (0:ℝ)) p
  have dg : ∀ x, HasDerivAt g (q x) x :=
    glue (fun x => hasDerivAt_const x (f 0)) df rfl z.symm
  have key : (fun y => f (clamp y)) = splice 1 g (fun _ => g 1) := by
    funext y
    unfold g splice clamp
    rcases le_or_gt y 1 with a|a
    · rw [min_eq_right a,if_pos a]
      rcases le_or_gt y 0 with b|b
      · rw [max_eq_left b,if_pos b]
      rw [max_eq_right b.le,if_neg (not_le.mpr b)]
    rw [min_eq_left a.le,if_neg (not_le.mpr a)]
    norm_num
  have e : p (clamp x)=splice 1 q (fun _ => 0) x := by
    unfold q splice clamp
    rcases le_or_gt x 1 with a|a
    · rw [min_eq_right a,if_pos a]
      rcases le_or_gt x 0 with b|b
      · rw [max_eq_left b,if_pos b,z]
      rw [max_eq_right b.le,if_neg (not_le.mpr b)]
    rw [min_eq_left a.le,if_neg (not_le.mpr a)]
    norm_num [o]
  rw [key,e]
  exact glue dg (fun y => hasDerivAt_const y (g 1)) rfl (by norm_num [q,splice,o]) x

def Q (x : ℝ) : ℝ := 30*x^2-60*x^3+30*x^4
def R (x : ℝ) : ℝ := 60*x-180*x^2+120*x^3

theorem P_deriv (x : ℝ) : HasDerivAt P (Q x) x := by
  have h := (((hasDerivAt_pow 3 x).const_mul 10).sub
    ((hasDerivAt_pow 4 x).const_mul 15)).add ((hasDerivAt_pow 5 x).const_mul 6)
  apply h.congr_deriv
  norm_num [Q];ring

theorem Q_deriv (x : ℝ) : HasDerivAt Q (R x) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul 30).sub
    ((hasDerivAt_pow 3 x).const_mul 60)).add ((hasDerivAt_pow 4 x).const_mul 30)
  apply h.congr_deriv
  norm_num [R];ring

def slope (x : ℝ) := Q (clamp x)
def curvature (x : ℝ) := R (clamp x)

theorem ramp_deriv (x : ℝ) : HasDerivAt ramp (slope x) x :=
  clipped P_deriv (by norm_num [Q]) (by norm_num [Q]) x

theorem slope_deriv (x : ℝ) : HasDerivAt slope (curvature x) x :=
  clipped Q_deriv (by norm_num [R]) (by norm_num [R]) x

end
end Diode.Bands.Quintic

