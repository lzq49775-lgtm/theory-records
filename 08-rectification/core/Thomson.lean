import UnitFlow

/-! The complementary comparison. With u the forward state, each
primitive increment is bounded above by that of a common top law. -/
namespace Diode.Bands.Response
noncomputable section
variable {ι V : Type} {d : Medium ι} {es : List (Rod ι V)} {a b : V}
variable {u v h : V → ℝ} {r f : ℝ}

theorem thomson (s : d.State a b u v es f r) (hf : 0 < f)
    (w : UnitLoad es a b h) (U : ℝ → ℝ)
    (cap : ∀ m x y, 0 ≤ x → x ≤ y → y ≤ d.L →
      d.K m y - d.K m x ≤ U y - U x) :
    f*(h b-h a) ≤ U d.L-U 0 := by
  let z := fun i => U (u i)
  have local_estimate (e : Rod ι V) (he : e ∈ es) :
      2*f*(e.w*(d.K e.m (u e.b)-d.K e.m (u e.a))*drop e h) ≤
        e.w*(d.K e.m (u e.b)-d.K e.m (u e.a))*drop e z+
          f^2*(e.w*drop e h*drop e h) := by
    let P := d.K e.m (u e.b)-d.K e.m (u e.a)
    have g : P*P ≤ P*drop e z := by
      rcases le_total (u e.a) (u e.b) with o|o
      · exact mul_le_mul_of_nonneg_left
          (cap _ _ _ (s.within e.a).1 o (s.within e.b).2.1)
          (sub_nonneg.mpr ((d.strict e.m).monotone o))
      have k := cap e.m _ _ (s.within e.b).1 o (s.within e.a).2.1
      exact mul_le_mul_of_nonpos_left (by unfold drop P z;linarith only [k])
        (sub_nonpos.mpr ((d.strict e.m).monotone o))
    have b := mul_le_mul_of_nonneg_left g (s.positive e he).le
    have e0 := mul_nonneg (s.positive e he).le (sq_nonneg (P-f*drop e h))
    unfold P at b e0
    linarith only [b,e0]
  have aux (l : List (Rod ι V)) (inc : ∀ e ∈ l, e ∈ es) :
      2*f*d.form u h l ≤ d.form u z l+f^2*E h h l := by
    induction l with
    | nil => simp [Medium.form,E]
    | cons e l ih =>
      have q := local_estimate e (inc e (List.mem_cons_self ..))
      have g := ih (fun i hi => inc i (List.mem_cons_of_mem e hi))
      rw [Medium.form,Medium.form,E]
      unfold drop at q ⊢
      linarith only [g,q]
  have q := aux es (fun _ p => p)
  rw [s.forward,s.forward,w] at q
  unfold z at q
  rw [s.data.1,s.data.2.1] at q
  apply le_of_mul_le_mul_left _ hf
  linarith only [q]

end
end Diode.Bands.Response

