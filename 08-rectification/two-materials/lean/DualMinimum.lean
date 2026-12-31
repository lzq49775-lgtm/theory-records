import DualSharp
namespace Diode.Dual
noncomputable section
open Bands
variable {ι : Type} [Subsingleton ι] [Nonempty ι] {d : Table ι}

theorem singleReciprocal {f r : ℝ} (h : d.Network f r) : f=r := by
  obtain ⟨_,_,V,a,b,u,v,es,w⟩ := h
  let m := Classical.choice (inferInstance : Nonempty ι)
  have swap (l : List (Rod ι V)) :
      d.form u (d.K m ∘ v) l = d.form v (d.K m ∘ u) l := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [Table.form,Table.form,ih,Subsingleton.elim e.m m]
      simp only [Function.comp_apply]
      ring
  obtain ⟨p,q,k,s⟩ := w.data
  have eq := swap es
  rw [w.forward,w.reverse] at eq
  simp only [Function.comp_apply,p,q,k,s] at eq
  exact mul_right_cancel₀ (sub_ne_zero.mpr (d.strict m d.Lpos).ne) eq

theorem singleOptimum [Fintype ι] {S : ℝ} (o : d.Optimal S) : Three.G d / S ≤ 1 := by
  have upper : ∀ q ∈ Three.rates d, q ≤ 1 := by
    rintro _ ⟨f,r,h,rfl⟩
    have e := singleReciprocal h
    rw [ratio,e,max_self,min_self,div_self h.2.1.ne']
  have p := o.2.2 _ _ o.2.1.sp o.1 zero_lt_one
  have l := le_trans ((one_le_div (lt_min o.1 zero_lt_one)).mpr
    ((min_le_left ..).trans (le_max_left ..))) p
  exact (div_le_one o.1).mpr ((csSup_le (Three.nonempty_rates d) upper).trans l)
end
end Diode.Dual
