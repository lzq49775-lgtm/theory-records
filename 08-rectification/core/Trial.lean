import Network

/-! A trial state need not satisfy the node equations. One cut, chosen by
the sign of the error, still compares its action with the true action.
This lemma permits different increasing constitutive functions on every
edge and does not require knowledge of the true error signs. -/
namespace Diode
noncomputable section

variable {V : Type} {lo hi : V} {es : List (Bond V)}
  {J T : Bond V → ℝ} {u U : V → ℝ} {f b : ℝ}

def IsCut (lo hi : V) (φ : V → ℝ) := φ lo = 0 ∧ φ hi = 1 ∧ ∀ p, φ p = 0 ∨ φ p = 1

def Comparable (es : List (Bond V)) (u U : V → ℝ) (J T : Bond V → ℝ) :=
  ∀ e ∈ es, ∃ P : ℝ → ℝ, Monotone P ∧
    J e = P (u e.b) - P (u e.a) ∧ T e = P (U e.b) - P (U e.a)

theorem trial_cut (ne : lo ≠ hi) (ul : u lo = U lo) (uh : u hi = U hi)
    (c : Comparable es u U J T) :
    ∃ φ, IsCut lo hi φ ∧ action T φ es ≤ action J φ es := by
  classical
  let φ := fun p => if U p < u p ∨ p=hi then (1:ℝ) else 0
  have hc : IsCut lo hi φ := by
    refine ⟨?_,?_,?_⟩
    · simp [φ,ul,ne]
    · simp [φ]
    · intro p
      unfold φ
      split <;> simp
  have zero (p) (h : φ p = 0) : u p ≤ U p := by
    by_contra! bad
    simp [φ,bad] at h
  have one (p) (h : φ p = 1) : U p ≤ u p := by
    by_cases hp : p=hi
    · subst p;exact uh.ge
    · simp [φ,hp] at h
      exact h.le
  refine ⟨φ,hc,?_⟩
  induction es with
  | nil => exact le_rfl
  | cons e l ih =>
    obtain ⟨P,m,j,t⟩ := c e (List.mem_cons_self ..)
    rw [action,action,j,t]
    refine add_le_add ?_ (ih (fun e he => c e (List.mem_cons_of_mem _ he)))
    rcases hc.2.2 e.a with a|a <;> rcases hc.2.2 e.b with z|z
    · simp [a,z]
    · rw [a,z]
      linarith only [m (zero e.a a),m (one e.b z)]
    · rw [a,z]
      linarith only [m (one e.a a),m (zero e.b z)]
    · simp [a,z]

theorem trial_lower (ne : lo ≠ hi) (ul : u lo = U lo) (uh : u hi = U hi)
    (c : Comparable es u U J T)
    (steady : ∀ φ, action J φ es = f * (φ hi - φ lo))
    (trial : ∀ φ, IsCut lo hi φ → b ≤ action T φ es) : b ≤ f := by
  obtain ⟨φ,h,k⟩ := trial_cut ne ul uh c
  simpa only [steady,h.1,h.2.1,sub_zero,mul_one] using (trial φ h).trans k

theorem trial_upper (ne : lo ≠ hi) (ul : u lo = U lo) (uh : u hi = U hi)
    (c : Comparable es u U (fun e => -J e) (fun e => -T e))
    (steady : ∀ φ, action J φ es = f * (φ hi - φ lo))
    (trial : ∀ φ, IsCut lo hi φ → action T φ es ≤ b) : f ≤ b := by
  have neg (F : Bond V → ℝ) (φ : V → ℝ) (l : List (Bond V)) :
      action (fun e => -F e) φ l = -action F φ l := by
    induction l with
    | nil => simp [action]
    | cons e l ih => rw [action,action,ih];ring
  obtain ⟨φ,h,k⟩ := trial_cut ne ul uh c
  rw [neg,neg,steady,h.1,h.2.1,sub_zero,mul_one,neg_le_neg_iff] at k
  exact k.trans (trial φ h)

end
end Diode

