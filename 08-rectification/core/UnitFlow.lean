import Response
import Medium

/-! A unit auxiliary current is bounded by one on every rod. Comparison
with the cold-to-hot minimum primitive gives a one-sided Rayleigh bound. -/
namespace Diode.Bands.Response
noncomputable section
variable {ι V : Type} {d : Medium ι} {es : List (Rod ι V)} {a b : V}
variable {u v h : V → ℝ} {r f : ℝ}

def UnitLoad (es : List (Rod ι V)) (a b : V) (h : V → ℝ) :=
  ∀ x, E h x es = x b - x a

theorem balance (s : d.State a b u v es f r) (hf : 0 < f) :
    ∃ h, UnitLoad es a b h := by
  apply represent s.positive (fun x => x b - x a)
  · intro x c y
    dsimp only [shift]
    ring
  intro x hx
  have zeroForm (l : List (Rod ι V)) (flat : Flat l x) : d.form u x l=0 := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have z : x e.b - x e.a = 0 := flat e (List.mem_cons_self ..)
      rw [Medium.form,z,ih (fun i hi => flat i (List.mem_cons_of_mem e hi))]
      ring
  have z := zeroForm es hx
  rw [s.forward] at z
  exact (mul_eq_zero.mp z).resolve_left hf.ne'

def step (h : V → ℝ) (t : ℝ) (i : V) : ℝ := if h i ≤ t then 0 else 1

theorem step_nn (h : V → ℝ) (t : ℝ) (i : Rod ι V) (p : 0 < i.w) :
    0 ≤ i.w * drop i h * drop i (step h t) := by
  rw [mul_assoc]
  apply mul_nonneg p.le
  unfold drop step
  split_ifs <;> linarith

theorem part (p : Positive es) (t : ℝ) (h : V → ℝ) :
    0 ≤ E h (step h t) es ∧
    ∀ e ∈ es, e.w*drop e h*drop e (step h t) ≤ E h (step h t) es := by
  induction es with
  | nil => exact ⟨le_refl _, by simp⟩
  | cons e l ih =>
    have z := step_nn h t e (p e (List.mem_cons_self ..))
    obtain ⟨nn,sm⟩ := ih (fun i hi => p i (List.mem_cons_of_mem e hi))
    rw [E]
    refine ⟨add_nonneg z nn,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with u|u
    · rw [u];exact le_add_of_nonneg_right nn
    exact (sm i u).trans (le_add_of_nonneg_left z)

theorem capacity (p : Positive es) (w : UnitLoad es a b h) (e : Rod ι V) (m : e ∈ es) :
    -1 ≤ e.w*drop e h ∧ e.w*drop e h ≤ 1 := by
  have cap (t : ℝ) : e.w*drop e h*drop e (step h t) ≤ 1 := by
    refine ((part p t h).2 e m).trans ?_
    rw [w]
    unfold step
    split_ifs <;> norm_num
  have q := p e m
  rcases lt_trichotomy (h e.a) (h e.b) with t|t|t
  · have g := cap (h e.a)
    have u : drop e (step h (h e.a))=1 := by
      simp only [drop,step,if_neg (not_le.mpr t),if_pos le_rfl,sub_zero]
    rw [u,mul_one] at g
    exact ⟨le_trans (by norm_num : (-1:ℝ) ≤ 0) (mul_pos q (sub_pos.mpr t)).le,g⟩
  · simp [drop,t]
  have g := cap (h e.b)
  have u : drop e (step h (h e.b))= -1 := by
    simp only [drop,step,if_neg (not_le.mpr t),if_pos le_rfl,zero_sub]
  rw [u] at g
  exact ⟨by linarith only [g],(mul_neg_of_pos_of_neg q (sub_neg.mpr t)).le.trans zero_le_one⟩

theorem rayleigh (s : d.State a b u v es f r) (hr : 0 < r)
    (w : UnitLoad es a b h) (B : ℝ → ℝ) (mono : Monotone B)
    (base : ∀ m x y, 0 ≤ x → x ≤ y → y ≤ d.L →
      B y - B x ≤ d.K m y - d.K m x) :
    B d.L-B 0 ≤ r*(h b-h a) := by
  let z := fun i => B (v i)
  have single (e : Rod ι V) (he : e ∈ es) :
      e.w*drop e z*drop e z ≤ e.w*(d.K e.m (v e.b)-d.K e.m (v e.a))*drop e z := by
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (s.positive e he).le
    rcases le_total (v e.a) (v e.b) with p|p
    · exact mul_le_mul_of_nonneg_right
        (base _ _ _ (s.within e.a).2.2.1 p (s.within e.b).2.2.2)
        (sub_nonneg.mpr (mono p))
    have j := base e.m _ _ (s.within e.b).2.2.1 p (s.within e.a).2.2.2
    exact mul_le_mul_of_nonpos_right (by unfold drop z;linarith only [j]) (sub_nonpos.mpr (mono p))
  have bound (l : List (Rod ι V)) (incl : ∀ e ∈ l, e ∈ es) : E z z l ≤ d.form v z l := by
    induction l with
    | nil => exact le_refl _
    | cons e l ih =>
      rw [E,Medium.form]
      exact add_le_add (single e (incl e (List.mem_cons_self ..)))
        (ih (fun i hi => incl i (List.mem_cons_of_mem e hi)))
  have up := bound es (fun _ he => he)
  rw [s.reverse] at up
  have nn := nonneg es (shift z r h) s.positive
  rw [add,swap es z,add,swap es h (shift z r h),add,swap es z h,w,w] at nn
  have ea : z a=B d.L := congrArg B s.data.2.2.1
  have eb : z b=B 0 := congrArg B s.data.2.2.2
  rw [ea,eb] at up nn
  apply le_of_mul_le_mul_left _ hr
  linarith only [nn,up]

end
end Diode.Bands.Response

