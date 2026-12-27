import UnitFlow

/-! A discrepancy counts only against rods of the other material.
The estimate needs control of the discrepancy only on rods carrying
nonzero auxiliary current. -/
namespace Diode.Bands.Response
noncomputable section
variable {V : Type} {d : Medium Bool} {es : List (Rod Bool V)} {a b : V}
variable {u v h : V → ℝ} {r f : ℝ}

def other (m : Bool) : List (Rod Bool V) → ℕ
  | [] => 0
  | e::l => (if e.m=m then 0 else 1)+other m l

theorem countBoth (l : List (Rod Bool V)) : other false l+other true l=l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases q : e.m <;> simp [other,q] <;> omega

def mix (d : Medium Bool) (u v : V → ℝ) (t : ℝ) (m : Bool) (i : V) :=
  d.K m (v i)+t*d.K m (u i)

def Spread (d : Medium Bool) (u v : V → ℝ) (t D : ℝ) (i : V) :=
  0 ≤ mix d u v t true i - mix d u v t false i ∧
  mix d u v t true i - mix d u v t false i ≤ D

private theorem product {x y D : ℝ} (c : -1 ≤ x ∧ x ≤ 1)
    (l : -D ≤ y) (r : y ≤ D) : x*y ≤ D := by
  rcases le_total 0 y with p|p
  · exact (mul_le_mul_of_nonneg_right c.2 p).trans (by simpa using r)
  exact (mul_le_mul_of_nonpos_right c.1 p).trans (by linarith only [l])

theorem one_term (s : d.State a b u v es f r) (w : UnitLoad es a b h)
    (m : Bool) (t D : ℝ) (dd : 0 ≤ D) (i : Rod Bool V) (hi : i ∈ es)
    (bound : drop i h ≠ 0 → Spread d u v t D i.a ∧ Spread d u v t D i.b) :
    i.w*drop i h*(drop i (mix d u v t i.m)-drop i (mix d u v t m)) ≤
      ((if i.m=m then 0 else 1 : ℕ):ℝ)*D := by
  by_cases eq : i.m=m
  · simp [eq]
  rw [if_neg eq,Nat.cast_one,one_mul]
  by_cases p : drop i h=0
  · simpa [p] using dd
  obtain ⟨⟨g,j⟩,⟨q,k⟩⟩ := bound p
  apply product (capacity s.positive w i hi)
  all_goals
    unfold drop
    cases m <;> cases z : i.m <;> simp [z] at eq <;> linarith only [g,j,q,k]

theorem label_bound (s : d.State a b u v es f r) (w : UnitLoad es a b h)
    (m : Bool) (t D : ℝ) (dd : 0 ≤ D)
    (bound : ∀ i ∈ es, drop i h ≠ 0 → Spread d u v t D i.a ∧ Spread d u v t D i.b) :
    (t*f-r)*(h b-h a) - (t-1)*(d.K m d.L-d.K m 0) ≤ (other m es:ℝ)*D := by
  have aux (l : List (Rod Bool V)) (inc : ∀ i ∈ l, i ∈ es) :
      d.form v h l+t*d.form u h l-E h (mix d u v t m) l ≤ (other m l:ℝ)*D := by
    induction l with
    | nil => simp [Medium.form,E,other]
    | cons i l ih =>
      have hi := inc i (List.mem_cons_self ..)
      have p := one_term s w m t D dd i hi (bound i hi)
      have q := ih (fun j hj => inc j (List.mem_cons_of_mem i hj))
      rw [Medium.form,Medium.form,E,other,Nat.cast_add]
      simp only [drop,mix] at p q ⊢
      linarith only [p,q]
  have z := aux es (fun _ he => he)
  rw [s.forward,s.reverse,w] at z
  unfold mix at z
  rw [s.data.1,s.data.2.1,s.data.2.2.1,s.data.2.2.2] at z
  linarith only [z]

end
end Diode.Bands.Response

