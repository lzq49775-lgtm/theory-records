import Grid
/-! Kernel reduction is run a row at a time. No large external oracle is trusted. -/
namespace Diode.Aux
noncomputable section

def rowOK (a d N : ℤ) (p q : Row) : Bool :=
  decide (p.p.x=0 ∧ q.p.x=0) && stripOK a d N p.y q.y p.p q.p p.tail q.tail

variable {a d N D : ℤ} {p q r : Row} {rs : List Row}

theorem append_row (h : rowOK a d N p q = true)
    (tail : panelOK a d N q (r::rs) = true) :
    panelOK a d N p (q::r::rs) = true := by
  rw [panelOK]
  simp only [rowOK] at h
  simp only [h, List.isEmpty_cons, Bool.false_eq_true, if_false, tail, Bool.and_self]

theorem final_row (h : rowOK a d N p q = true) (hy : q.y=N) :
    panelOK a d N p [q] = true := by
  rw [panelOK]
  simp only [rowOK] at h
  rw [if_pos (by rfl : ([] : List Row).isEmpty = true), h, decide_eq_true hy]
  rfl

theorem finish_grid (h : 0 < D ∧ a ≤ d ∧ p.y=0)
    (b : panelOK (D*a) (D*d) (D*N) p rs = true) : check a d N D p rs = true := by
  unfold check
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h,b⟩

end
end Diode.Aux

