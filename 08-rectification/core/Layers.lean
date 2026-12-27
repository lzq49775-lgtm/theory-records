import Optimiser
import Patch

/-!
Add one strip to an upper-bound certificate. Its cost in the terminal
difference is one copy of the exact series optimum. Envelopes need only
match along the portion of the comparison curve traversed by this strip.
-/
namespace Diode.Bands.Table
noncomputable section
open Aux Patch

variable {ι : Type} {d : Table ι} {R x X y Y : ℝ} {p q : ℕ}

def Paid (d : Table ι) (R : ℝ) (p : ℕ) (x y : ℝ) :=
  ∃ (F : Scalar) (G : ℝ → ℝ), (∀ m, Good (d.K m) F G d.L y d.L) ∧
    F 0 d.L = 0 ∧ G d.L = 0 ∧ G y ≤ p*R ∧
    Antitone (fun u => F u y) ∧ (∀ u, 0 ≤ F u y) ∧
    (0 < x → ∀ u, u ≤ x → 1 ≤ F u y)

theorem beginAt (d : Table ι) (R : ℝ) : d.Paid R 0 0 d.L := by
  refine ⟨fun _ _ => 0,fun _ => 0,?_,rfl,rfl,by simp,fun _ _ _ => le_rfl,
    fun _ => le_rfl,fun a => False.elim (lt_irrefl _ a)⟩
  intro m
  exact flat (d.strict m).monotone (fun _ _ _ => le_rfl) (B := fun _ => 0) (fun _ _ _ => le_rfl)

theorem Paid.more (w : d.Paid R p x y) (hr : 0 < R) (e : p ≤ q) :
    d.Paid R q x y := by
  obtain ⟨F,G,h,a,b,c,t⟩ := w
  exact ⟨F,G,h,a,b,c.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) hr.le),t⟩

variable [Fintype ι] [Nonempty ι]

set_option maxHeartbeats 1200000 in
theorem Paid.advance (w : d.Paid R p x y) (hr : 0 < R)
    (hY : 0 ≤ Y) (h : Y < y) (hy : y ≤ d.L) (j : ℕ)
    (matchAt : d.U j X-d.U j x = R*(d.B j y-d.B j Y)) :
    d.Paid R (p+1) X Y := by
  obtain ⟨F,G,safe,origin,init,limit,dec,nonneg,done⟩ := w
  let U := d.U j
  let B := d.B j
  let r := 1/(R*(B y-B Y))
  have gap := mul_pos hr (sub_pos.mpr (B.strictMono h))
  have hp : 0 < r := one_div_pos.mpr gap
  have e : r*(R*(B y-B Y)) = 1 := one_div_mul_cancel gap.ne'
  have eq : U X-U x = R*(B y-B Y) := matchAt
  let a := r*(U x+2*R*B y)
  let b := G y+r*R^2*B y
  let f := fun u v => a-r*(U u+2*R*B v)
  let g := fun v => b-r*R^2*B v
  let hF := fun u v => max (F u y) (min 1 (f u v))
  have gm : Antitone g := fun _ _ hv =>
    sub_le_sub_left (mul_le_mul_of_nonneg_left (B.monotone hv) (by positivity)) _
  have fm (v : ℝ) : Antitone (fun u => hF u v) := by
    intro u u' hu
    apply max_le_max (dec hu)
    apply min_le_min le_rfl
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (add_le_add_right (U.monotone hu) _) hp.le) _
  have g0 : g y = G y := by simp [g,b]
  have f0 (u : ℝ) (hu : 0 ≤ u) : hF u y = F u y := by
    apply max_eq_left
    rcases lt_or_ge u x with o|o
    · exact (min_le_left _ _).trans (done (hu.trans_lt o) u o.le)
    · apply (min_le_right _ _).trans
      have z := mul_le_mul_of_nonneg_left (U.monotone o) hp.le
      dsimp [f,a]
      linarith only [z,nonneg u]
  have f1 (u : ℝ) (hu : u ≤ X) : 1 ≤ hF u Y := by
    have v : 1 ≤ f u Y := by
      unfold f a
      linarith only [mul_le_mul_of_nonneg_left (U.monotone hu) hp.le,
        congrArg (fun q => r*q) eq,e]
    exact (le_min le_rfl v).trans (le_max_right _ _)
  have g1 : g Y = G y+R := by
    unfold g b
    linarith only [congrArg (fun q => R*q) e]
  have lower (m : ι) : Good (d.K m) hF g d.L Y y := by
    have hk := (d.strict m).monotone
    have base : Good (d.K m) f g d.L Y y :=
      scaled (U := U) (B := B) hk B.monotone (one_div_pos.mpr (d.kp m j))
        (fun _ _ => d.compareU j m)
        (fun _ _ a h b => d.compareB j m (hY.trans a) h (b.trans hy))
        R a b hp.le
    exact (flat hk gm dec).sup
      ((flat hk gm (B := fun _ => 1) (fun _ _ _ => le_rfl)).inf base)
  let nextF := fun u v => if y ≤ v then F u v else hF u v
  let nextG := fun v => if y ≤ v then G v else g v
  refine ⟨nextF,nextG,?_,by simp [nextF,hy,origin],by simp [nextG,hy,init],?_,?_,?_,?_⟩
  · intro m
    apply safe_stack (e := y) (d.strict m) (d.cont m)
    · apply Safe.congr (lower m)
      intro u v hu _ _ hv
      rcases hv.eq_or_lt with o|o
      · subst v
        simp only [pair,nextF,nextG,if_pos le_rfl,g0,f0 u hu]
      · simp only [pair,nextF,nextG,if_neg (not_le.mpr o)]
    · apply Safe.congr (safe m)
      intro u v _ _ hv _
      simp only [pair,nextF,nextG,if_pos hv]
  · simp only [nextG,if_neg (not_le.mpr h),g1,Nat.cast_add,Nat.cast_one]
    linarith only [limit]
  · simpa only [nextF,if_neg (not_le.mpr h)] using fm Y
  · intro u
    simp only [nextF,if_neg (not_le.mpr h)]
    exact (nonneg u).trans (le_max_left _ _)
  · intro _ u hu
    simp only [nextF,if_neg (not_le.mpr h)]
    exact f1 u hu

end
end Diode.Bands.Table

