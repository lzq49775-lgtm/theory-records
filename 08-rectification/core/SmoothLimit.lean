import Smooth

/-! The nominal smooth comparison and its stability under a one-percent
bound on every increment of the material primitive. -/
namespace Diode.Smooth
noncomputable section
open Material

variable {x X f r : ℝ} {J : Material → ℝ → ℝ}

theorem k65 : K C (65/4)=32 := by rw [K,pHigh le_rfl];norm_num

theorem onto : Function.Surjective (K C) := by
  intro z
  rcases le_or_gt z 0 with l|l
  · exact ⟨z,by rw [K,pLow (by linarith)];ring⟩
  have h : z ≤ K C z := by
    have a := (pRange l.le).1
    rw [pLow (by norm_num : (0:ℝ) ≤ 63/4)] at a
    rw [K];linarith
  exact Exists.imp (fun _ w => w.2)
    (intermediate_value_Icc l.le cont.continuousOn
      (show z ∈ Set.Icc (K C 0) (K C z) from ⟨(masses.2.2.2 C).le.trans l.le,h⟩))

def inv : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ (strict C) onto
def curve (x : ℝ) := if x ≤ 19 then 21-x/4 else inv.symm (16*(21-x))

theorem front (h : x ≤ 19) : curve x=21-x/4 := if_pos h

theorem back (h : 19 ≤ x) : K C (curve x)=16*(21-x) := by
  rcases h.eq_or_lt with q|q
  · rw [← q,front le_rfl]
    convert k65 using 1 <;> norm_num
  rw [curve,if_neg (not_le.mpr q)]
  exact inv.apply_symm_apply _

theorem falls (o : x ≤ X) : curve X ≤ curve x := by
  rcases le_or_gt X 19 with h|h
  · rw [front h,front (o.trans h)];linarith
  apply (strict C).le_iff_le.mp
  rw [back h.le]
  rcases le_or_gt 19 x with t|t
  · rw [back t];linarith
  rw [front t.le]
  have a := (strict C).monotone (show (65:ℝ)/4 ≤ 21-x/4 by linarith)
  rw [k65] at a
  linarith

theorem endpts : curve 0=21 ∧ curve 21=0 := by
  constructor
  · rw [front (by norm_num)];norm_num
  apply (strict C).injective
  rw [back (by norm_num),masses.2.2.2];norm_num

private theorem matchB (h : x ≤ 19) : K B x+4*K B (curve x)=336-63*Q x := by
  rw [front h,K,K,pHigh (by linarith : 65/4 ≤ 21-x/4)]
  have q : 16*(21-x/4-17)= -(4*(x-16)) := by ring
  unfold P Q
  rw [q]
  linarith only [mirror (4*(x-16))]

private theorem first (m : Material) (o : x ≤ X) (b : X ≤ 19) :
    K m X+4*K m (curve X) ≤ K m x+4*K m (curve x) := by
  cases m with
  | A => rw [front b,front (o.trans b)];simp only [K];linarith
  | B => rw [matchB b,matchB (o.trans b)];linarith only [(qRange o).1]
  | C =>
    have t := (order o).2.2
    rw [front b,front (o.trans b)]
    have z (y : ℝ) (h : y ≤ 19) : K C (21-y/4) = (21-y/4)+63*(21-y/4-16) := by
      rw [K,pHigh (by linarith)]
    rw [z X b,z x (o.trans b)]
    linarith only [t]

private theorem last (m : Material) (a : 19 ≤ x) (o : x ≤ X) :
    K m X+4*K m (curve X) ≤ K m x+4*K m (curve x) := by
  have p := back a
  have q := back (a.trans o)
  have t (y : ℝ) (h : 19 ≤ y) : K B (curve y)=K C (curve y) := by
    have k : curve y ≤ 65/4 := by
      apply (strict C).le_iff_le.mp
      rw [k65,back h];linarith
    rw [K,K,qLow (by linarith)];ring
  have g (y : ℝ) (h : 19 ≤ y) : K B y=y+63 := by
    rw [K,qHigh (by linarith),pHigh (by linarith)];ring
  cases m with
  | A =>
    simp only [K]
    linarith only [p,q,(order (falls o)).2.2]
  | B =>
    rw [t X (a.trans o),t x a,g X (a.trans o),g x a];linarith
  | C => linarith only [p,q,(order o).2.2]

theorem wall (m : Material) (o : x ≤ X) :
    K m X+4*K m (curve X) ≤ K m x+4*K m (curve x) := by
  rcases le_or_gt X 19 with h|h
  · exact first m o h
  rcases le_or_gt 19 x with t|t
  · exact last m t o
  exact (last m le_rfl h.le).trans (first m t.le le_rfl)

theorem bilayer : SP K 0 21 21 0 4 1 ∧
    ∀ f r, SP K 0 21 21 0 f r → 0 < f → 0 < r → ratio f r ≤ 4 := by
  constructor
  · apply SP.series (t:=19) (z:=65/4)
    · convert SP.link (K:=K) A (4/19) (by norm_num) 0 19 21 (65/4) using 1 <;> norm_num [K]
    · have a : K C 19=208 := by rw [K,pHigh (by norm_num)];norm_num
      convert SP.link (K:=K) C (1/32) (by norm_num) 19 21 (65/4) 0 using 1 <;>
        norm_num [a,k65,masses.2.2.1,masses.2.2.2 C]
  have lim {p q : ℝ} (s : SP K 0 21 21 0 p q) : p ≤ 4*q :=
    s.compare strict (by norm_num) curve (fun m _ _ => wall m)
      (by norm_num) endpts.1.le endpts.2.ge
  exact fun _ _ s a b => ratio_le a b (lim s) (lim s.flip)

/-- Bounds on primitive increments follow by integrating the relative
pointwise tolerance. Positive linear tails may be appended outside [0,21]. -/
def Perturbed (J : Material → ℝ → ℝ) :=
  ∀ m x X, x ≤ X → 99/100*(K m X-K m x) ≤ J m X-J m x ∧
    J m X-J m x ≤ 101/100*(K m X-K m x)

theorem Perturbed.strictJ (h : Perturbed J) (m : Material) : StrictMono (J m) := by
  intro x y o
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num)
    (sub_pos.mpr (strict m o))) (h m x y o.le).1)

theorem Perturbed.sp (h : Perturbed J) (s : SP J 0 21 21 0 f r)
    (hf : 0 < f) (hr : 0 < r) : ratio f r ≤ 404/99 := by
  have lim {p q : ℝ} (t : SP J 0 21 21 0 p q) : p ≤ 404/99*q := by
    apply t.compare h.strictJ (by norm_num) curve _ (by norm_num) endpts.1.le endpts.2.ge
    intro m a b o
    dsimp
    linarith only [wall m o,(h m a b o).2,(h m _ _ (falls o)).1]
  exact ratio_le hf hr (lim s) (lim s.flip)

end
end Diode.Smooth

