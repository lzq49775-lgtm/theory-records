import Strip

/-! Pasting rows, and a soundness theorem for the whole integer checker. -/

namespace Diode.Aux
noncomputable section

structure Row where
  y : ℤ
  p : Entry
  tail : List Entry

def Row.east (z : Row) := last z.p z.tail

def finish (p : Row) : List Row → Val
  | [] => p.p.z
  | t::ts => finish t ts

def panelOK (a d N : ℤ) (p : Row) : List Row → Bool
  | [] => false
  | q::qs => decide (p.p.x=0 ∧ q.p.x=0) &&
    stripOK a d N p.y q.y p.p q.p p.tail q.tail &&
    (if qs.isEmpty then decide (q.y=N) else panelOK a d N q qs)

structure Panel (a d N : ℤ) (p : Row) (ps : List Row) (W : Field) : Prop where
  pos : (p.y:ℝ) < N
  good : On a d W 0 N p.y N
  south : ∀ x : ℝ, 0 ≤ x → x ≤ N → W x p.y = trace p.p p.tail x
  se : W N p.y = p.east.toPair
  nw : W 0 N = (finish p ps).toPair

variable {a d N : ℤ} {p q : Row} {ps qs : List Row} {B T : Field}

private theorem endpoints
    (st : Strip a d N p.y q.y p.p q.p p.tail q.tail B) (h : p.p.x=0) :
    B N p.y = p.east.toPair ∧ B 0 q.y = q.p.z.toPair := by
  have h₁ := st.right p.y le_rfl st.yPos.le
  have h₂ := st.left q.y st.yPos.le le_rfl
  rw [coord_start] at h₁
  rw [h,Int.cast_zero,coord_end st.yPos] at h₂
  constructor
  · simpa [blend,Row.east] using h₁
  · rw [h₂]
    unfold blend
    exact Prod.ext (by dsimp;ring) (by dsimp;ring)

private theorem panel_last (st : Strip a d N p.y q.y p.p q.p p.tail q.tail B)
    (h : p.p.x=0) (hy : q.y=N) : Panel a d N p [q] B := by
  subst N
  obtain ⟨h₁,h₂⟩ := endpoints st h
  refine ⟨st.yPos,?_,?_,h₁,h₂⟩
  · have t := st.good
    rw [h] at t
    exact t
  · intro x i j
    exact st.south x (by simpa [h] using i) j

private theorem panel_join (had : a ≤ d)
    (st : Strip a d N p.y q.y p.p q.p p.tail q.tail B)
    (h : p.p.x=0) (tp : Panel a d N q qs T) :
    ∃ W, Panel a d N p (q::qs) W := by
  let W : Field := fun x y => if y ≤ q.y then B x y else T x y
  obtain ⟨h₁,_⟩ := endpoints st h
  refine ⟨W,st.yPos.trans tp.pos,?_,?_,?_,?_⟩
  · intro m
    have had' : (a:ℝ) ≤ d := by exact_mod_cast had
    have s := st.good m
    rw [h] at s
    apply safe_stack (e := q.y) (law_strict had' (by norm_num : (0:ℝ) ≤ 63) m)
      (continuous_law _ _ _ _)
    · exact s.congr (by intro x y _ _ _ hl; simp only [W,if_pos hl])
    · apply (tp.good m).congr
      intro x y i j k _
      dsimp only [W]
      split
      · rename_i hy
        rw [le_antisymm hy k, st.north x (by simpa [h] using i) j,
          tp.south x (by simpa using i) j]
      · rfl
  · intro x i j
    simp only [W, if_pos st.yPos.le]
    exact st.south x (by simpa [h] using i) j
  · simpa only [W, if_pos st.yPos.le] using h₁
  · simp only [W,if_neg (not_le.mpr tp.pos),finish]
    exact tp.nw

theorem panel_sound (had : a ≤ d) (h : panelOK a d N p ps = true) :
    ∃ W, Panel a d N p ps W := by
  induction ps generalizing p with
  | nil => simp [panelOK] at h
  | cons q qs ih =>
    rw [panelOK] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨h₁,_⟩,hs⟩,ht⟩ := h
    obtain ⟨b,st⟩ := strip_sound had hs
    cases qs with
    | nil =>
      simp at ht
      exact ⟨b,panel_last st h₁ ht⟩
    | cons r rs =>
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false] at ht
      obtain ⟨t,tp⟩ := ih ht
      exact panel_join had st h₁ tp

private theorem hp_scale {D : ℝ} (hD : 0 < D) (t x : ℝ) :
    hp (D*t) (D*x) = D * hp t x := by
  rcases le_total x t with h|h
  · rw [hp_low (mul_le_mul_of_nonneg_left h hD.le),hp_low h,mul_zero]
  · rw [hp_high (mul_le_mul_of_nonneg_left h hD.le),hp_high h,mul_sub]

private theorem law_scale {D : ℝ} (hD : 0 < D) (t s x : ℝ) (m : Material) :
    law (D*t) (D*s) 63 m (D*x) = D * law t s 63 m x := by
  cases m <;> simp only [law,ramp,hp_scale hD] <;> ring

def check (a d N D : ℤ) (p : Row) (ps : List Row) : Bool :=
  decide (0 < D ∧ a ≤ d ∧ p.y=0) && panelOK (D*a) (D*d) (D*N) p ps

def df (p : Row) (ps : List Row) := p.east.f - (finish p ps).f
def dg (p : Row) (ps : List Row) := p.east.g - (finish p ps).g

/-- The certificate bounds *all* paired solutions of finite networks, not
only those whose node temperatures coincide with grid knots. -/
theorem grid_bound {D : ℤ} (h : check a d N D p ps = true)
    {V : Type} {lo hi : V} {u v : V → ℝ} {es : List (Bond V)} {f r : ℝ}
    (net : Device (law a d 63) N lo hi u v es f r) :
    f * (df p ps : ℝ) ≤ r * (dg p ps : ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hd,had,hp⟩,ok⟩ := h
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  obtain ⟨W,w⟩ := panel_sound (mul_le_mul_of_nonneg_left had hd.le) ok
  let F := fun x y : ℝ => (W (D*x) (D*y)).1
  let G := fun x y : ℝ => (W (D*x) (D*y)).2
  have step : ∀ (m : Material) (x y X Y : ℝ),
      (0 ≤ x ∧ x ≤ N ∧ 0 ≤ y ∧ y ≤ N) → (0 ≤ X ∧ X ≤ N ∧ 0 ≤ Y ∧ Y ≤ N) →
      (law a d 63 m X - law a d 63 m x) * (F X Y - F x y) +
      (law a d 63 m Y - law a d 63 m y) * (G X Y - G x y) ≤ 0 := by
    intro m x y X Y e e'
    have s := w.good m
    simp only [hp, Int.cast_zero, Int.cast_mul] at s
    have h₀ {t : ℝ} (j : 0 ≤ t) := mul_nonneg hd'.le j
    have h₁ {t : ℝ} (j : t ≤ N) := mul_le_mul_of_nonneg_left j hd'.le
    have b := s (h₀ e.1) (h₁ e.2.1) (h₀ e.2.2.1) (h₁ e.2.2.2)
      (h₀ e'.1) (h₁ e'.2.1) (h₀ e'.2.2.1) (h₁ e'.2.2.2)
    simp only [sec,Int.cast_mul, law_scale hd', ← mul_sub, mul_assoc,
      ← mul_add] at b
    exact nonpos_of_mul_nonpos_right b hd'
  have t := net.secant F G step
  have h₁ := w.se
  have h₂ := w.nw
  rw [hp,Int.cast_zero, Int.cast_mul] at h₁
  rw [Int.cast_mul] at h₂
  simpa only [F,G,mul_zero,h₁,h₂, Val.toPair,df,dg,Int.cast_sub] using t

end
end Diode.Aux

