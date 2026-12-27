import UnitFlow

/-! A cut separates no current-carrying edge from both terminals unless
it meets a rod. If the chosen scalar changes by more than D on every
crossing, and the true joint rod potential has the same sign there,
Kirchhoff's law would give a strictly positive total across the cut. -/
namespace Diode.Bands.Response
noncomputable section
variable {ι V : Type} {d : Medium ι} {es : List (Rod ι V)} {a b : V}
variable {u v h : V → ℝ} {r f : ℝ}

def joint (d : Medium ι) (u v : V → ℝ) (e : Rod ι V) : ℝ :=
  d.K e.m (u e.b)-d.K e.m (u e.a)+(d.K e.m (v e.b)-d.K e.m (v e.a))

theorem insulated (p : Positive es) (w : UnitLoad es a b h) (z : V → ℝ)
    (t : ℝ) (lo : z a ≤ t) (hi : z b ≤ t) (flat : Flat es (step z t))
    (e : Rod ι V) (he : e ∈ es) (active : drop e h ≠ 0) :
    max (z e.a) (z e.b) ≤ t := by
  let g := fun i => h i*step z t i
  have same (l : List (Rod ι V)) (inc : ∀ e ∈ l, e ∈ es) : E g g l=E h g l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have eq : step z t i.b=step z t i.a :=
        sub_eq_zero.mp (flat i (inc i (List.mem_cons_self ..)))
      rw [E,E,ih (fun j m => inc j (List.mem_cons_of_mem i m))]
      unfold drop g
      rw [eq]
      unfold step
      split <;> ring
  have zero : E g g es=0 := by
    rw [same es (fun _ he => he),w]
    simp [g,step,lo,hi]
  have fl := flat_of_zero es g p zero e he
  have eq : step z t e.b=step z t e.a := sub_eq_zero.mp (flat e he)
  unfold drop g at fl
  rw [eq,← sub_mul] at fl
  have q := (mul_eq_zero.mp fl).resolve_left active
  rw [q] at eq
  apply max_le
  · by_contra s;simp [step,s] at q
  · by_contra s;simp [step,s] at eq

theorem balanced_cut (s : d.State a b u v es f r) (x : V → ℝ)
    (ab : x a=x b) (strict : ∀ e ∈ es, drop e x ≠ 0 → 0 < joint d u v e * drop e x) :
    Flat es x := by
  have aux (l : List (Rod ι V)) (inc : ∀ e ∈ l, e ∈ es) :
      0 ≤ d.form u x l+d.form v x l ∧
      (d.form u x l+d.form v x l=0 → Flat l x) := by
    induction l with
    | nil => exact ⟨by simp [Medium.form],by intro _ i he;simp at he⟩
    | cons i l ih =>
      obtain ⟨pos,tail⟩ := ih (fun j hj => inc j (List.mem_cons_of_mem i hj))
      have hi := inc i (List.mem_cons_self ..)
      have eq : d.form u x (i::l)+d.form v x (i::l) =
          i.w*(joint d u v i*drop i x)+(d.form u x l+d.form v x l) := by
        rw [Medium.form,Medium.form]
        unfold joint drop
        ring
      rw [eq]
      by_cases z : drop i x=0
      · rw [z,mul_zero,mul_zero,zero_add]
        refine ⟨pos,fun h j hj => ?_⟩
        rcases List.mem_cons.mp hj with g|g
        · rw [g,z]
        exact tail h j g
      have q := add_pos_of_pos_of_nonneg (mul_pos (s.positive i hi) (strict i hi z)) pos
      exact ⟨q.le,fun e => (q.ne' e).elim⟩
  exact (aux es (fun i hi => hi)).2 (by rw [s.forward,s.reverse,ab];ring)

theorem short_crossing (s : d.State a b u v es f r) (w : UnitLoad es a b h)
    (z : V → ℝ) (D : ℝ)
    (err : ∀ i ∈ es, -D ≤ joint d u v i - drop i z ∧ joint d u v i - drop i z ≤ D)
    (e : Rod ι V) (he : e ∈ es) (active : drop e h ≠ 0)
    (t : ℝ) (lo : z a ≤ t) (hi : z b ≤ t) (beyond : t < max (z e.a) (z e.b)) :
    ∃ i ∈ es, t < max (z i.a) (z i.b) ∧ max (z i.a) (z i.b) ≤ t+D := by
  by_contra bad
  have strict (i : Rod ι V) (m : i ∈ es) (u0 : drop i (step z t) ≠ 0) :
      0 < joint d u v i * drop i (step z t) := by
    obtain ⟨l,r⟩ := err i m
    unfold drop at l r
    have tgt : t < max (z i.a) (z i.b) → t+D < max (z i.a) (z i.b) :=
      fun less => lt_of_not_ge (fun s => bad ⟨i,m,less,s⟩)
    unfold drop step at u0 ⊢
    by_cases P : z i.b ≤ t <;> by_cases Q : z i.a ≤ t
    · simp [P,Q] at u0
    · rw [if_pos P,if_neg Q]
      have g := tgt ((not_le.mp Q).trans_le (le_max_left _ _))
      rw [max_eq_left (by linarith : z i.b ≤ z i.a)] at g
      linarith only [g,r,P]
    · rw [if_neg P,if_pos Q]
      have g := tgt ((not_le.mp P).trans_le (le_max_right _ _))
      rw [max_eq_right (by linarith : z i.a ≤ z i.b)] at g
      linarith only [g,l,Q]
    simp [P,Q] at u0
  have fl := balanced_cut s (step z t) (by simp [step,lo,hi]) strict
  exact (not_le.mpr beyond) (insulated s.positive w z t lo hi fl e he active)

end
end Diode.Bands.Response

