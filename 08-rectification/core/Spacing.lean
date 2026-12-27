import Reach

/-! Reachable joint potential levels are separated by at most the
largest possible discrepancy from a material potential. -/
namespace Diode.Bands.Response
noncomputable section
variable {ι V : Type} {d : Medium ι} {es : List (Rod ι V)} {a b : V}
variable {u v h : V → ℝ} {r f : ℝ}

theorem spacing {I : Type} (right : I → ℝ) (y D : ℝ) (dd : 0 ≤ D)
    (n : ℕ) (l : List I) (x : ℝ) (sz : l.length=n)
    (step : ∀ t, x ≤ t → t < y → ∃ i ∈ l, t < right i ∧ right i ≤ t+D) :
    y ≤ x+n*D := by
  induction n generalizing l x with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    by_contra bad
    obtain ⟨i,m,_⟩ := step x le_rfl (not_le.mp bad)
    rw [List.length_eq_zero_iff.mp sz] at m
    simp at m
  | succ n ih =>
    rw [Nat.cast_succ]
    rcases le_or_gt y x with p|p
    · exact p.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) dd))
    obtain ⟨i,m,gt,cap⟩ := step x le_rfl p
    obtain ⟨a,b,ab⟩ := List.append_of_mem m
    have small : (a++b).length=n := by
      rw [ab] at sz
      simp only [List.length_append,List.length_cons] at sz ⊢
      omega
    have next (t : ℝ) (low : right i ≤ t) (top : t < y) :
        ∃ j ∈ a++b, t < right j ∧ right j ≤ t+D := by
      obtain ⟨j,hj,v,w⟩ := step t (gt.le.trans low) top
      refine ⟨j,?_,v,w⟩
      rw [ab,List.mem_append,List.mem_cons] at hj
      rw [List.mem_append]
      rcases hj with h|h|h
      · exact Or.inl h
      · subst j;exact (not_le.mpr v low).elim
      exact Or.inr h
    linarith only [ih (a++b) (right i) small next,cap]

theorem accessible (s : d.State a b u v es f r) (w : UnitLoad es a b h)
    (z : V → ℝ) (base D : ℝ) (dd : 0 ≤ D) (lo : z a ≤ base) (hi : z b ≤ base)
    (err : ∀ i ∈ es, -D ≤ joint d u v i - drop i z ∧ joint d u v i - drop i z ≤ D)
    (e : Rod ι V) (he : e ∈ es) (active : drop e h ≠ 0) :
    max (z e.a) (z e.b) ≤ base+es.length*D := by
  apply spacing (fun i : Rod ι V => max (z i.a) (z i.b)) _ D dd _ es base rfl
  exact fun t bt gt => short_crossing s w z D err e he active t (lo.trans bt) (hi.trans bt) gt

end
end Diode.Bands.Response

