import SmoothLimit

/-! Under the same tolerance any network with at most two labels obeys
the same upper bound. Arbitrary topology and positive rod sizes are allowed. -/
namespace Diode.Smooth
noncomputable section
open Material

variable {J : Material → ℝ → ℝ}
variable {V : Type} {lo hi : V} {u v : V → ℝ} {es : List (Bond V)} {f r : ℝ}

private theorem inflate (j : Perturbed J) {m : Material} {U L : ℝ → ℝ} {c : ℝ}
    (p : 0 < c) (g : Sandwich U (K m) L c) :
    Sandwich (fun x => 101/100*U x) (J m) (fun x => 99/100*L x) c := by
  intro x y h
  obtain ⟨a,b⟩ := g x y h
  have q := j m x y h
  exact ⟨by linarith only [a,mul_le_mul_of_nonneg_left q.1 p.le],
    by linarith only [b,mul_le_mul_of_nonneg_left q.2 p.le]⟩

private theorem comparePair (j : Perturbed J) (net : Device J 21 lo hi u v es f r)
    (U L : ℝ → ℝ) (mon : StrictMono L) (mass : U 21-U 0=4*(L 21-L 0))
    (law : ∀ e ∈ es, ∃ c, 0 < c ∧ Sandwich U (K e.m) L c) : f ≤ 404/99*r := by
  apply net.envelope (fun x => 101/100*U x) (fun x => 99/100*L x) (by norm_num)
  · intro a b t;exact mul_le_mul_of_nonneg_left (mon.monotone t) (by norm_num)
  · exact sub_pos.mpr (mul_lt_mul_of_pos_left (mon (by norm_num : (0:ℝ)<21)) (by norm_num))
  · linarith only [mass]
  intro e he
  obtain ⟨c,p,g⟩ := law e he
  exact ⟨c,p,inflate j p g⟩

private theorem two (j : Perturbed J) (net : Device J 21 lo hi u v es f r)
    (absent : ∃ m, ∀ e ∈ es, e.m ≠ m) : f ≤ 404/99*r := by
  obtain ⟨a,b,c,d⟩ := masses
  obtain ⟨m,hm⟩ := absent
  cases m with
  | A =>
    apply comparePair j net (K C) (K B) (strict B) (by rw [b,c,d,d];norm_num)
    intro e h
    refine ⟨1,zero_lt_one,?_⟩
    intro x y l
    have t := (order l).2.1
    cases q : e.m with
    | A => exact (hm e h q).elim
    | B => exact by rw [one_mul];exact ⟨le_rfl,t⟩
    | C => exact by rw [one_mul];exact ⟨t,le_rfl⟩
  | B =>
    apply comparePair j net (fun x => 64*x) (K C) (strict C) (by rw [c,d];norm_num)
    intro e h
    cases q : e.m with
    | A =>
      refine ⟨64,by norm_num,?_⟩
      intro x y l
      exact ⟨(order l).2.2,by simp only [K];linarith⟩
    | B => exact (hm e h q).elim
    | C =>
      refine ⟨1,zero_lt_one,?_⟩
      intro x y l
      rw [one_mul]
      exact ⟨le_rfl,by dsimp only;rw [← mul_sub];exact (order l).2.2⟩
  | C =>
    apply comparePair j net (K B) (K A) (strict A) (by rw [a,b,d,d];norm_num)
    intro e h
    refine ⟨1,zero_lt_one,?_⟩
    intro x y l
    have t := (order l).1
    cases q : e.m with
    | A => exact by rw [one_mul];exact ⟨le_rfl,t⟩
    | B => exact by rw [one_mul];exact ⟨t,le_rfl⟩
    | C => exact (hm e h q).elim

theorem Perturbed.pairs (j : Perturbed J) (net : Device J 21 lo hi u v es f r)
    (hf : 0 < f) (hr : 0 < r) (absent : ∃ m, ∀ e ∈ es, e.m ≠ m) :
    ratio f r ≤ 404/99 := by
  refine ratio_le hf hr (two j net absent) (two j net.flip ?_)
  obtain ⟨m,h⟩ := absent
  refine ⟨m,?_⟩
  intro e he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  exact h b hb

end
end Diode.Smooth

