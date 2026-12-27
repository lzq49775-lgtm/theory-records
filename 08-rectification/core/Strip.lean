import GridCell

/-! Soundness of finite rectangular strips with a common value at each knot. -/

namespace Diode.Aux
noncomputable section

def On (a d : ℤ) (W : Field) (i j k l : ℤ) : Prop :=
  ∀ m, Safe (law a d 63 m) W i j k l

structure Entry where
  x : ℤ
  z : Val

def trace (p : Entry) (tail : List Entry) (x : ℝ) : Pair :=
  match tail with
  | [] => p.z.toPair
  | q :: qs => if x ≤ (q.x:ℝ) then blend p.z.toPair q.z.toPair (coord p.x q.x x)
               else trace q qs x

def last (p : Entry) (tail : List Entry) : Val :=
  match tail with
  | [] => p.z
  | q :: qs => last q qs

def stripOK (a d N k l : ℤ) (p r : Entry) (ps rs : List Entry) : Bool :=
  match ps,rs with
  | q::qs, s::ss =>
    decide (p.x=r.x ∧ q.x=s.x) &&
    box a d p.x q.x k l p.z q.z r.z s.z &&
    (if qs.isEmpty then ss.isEmpty && decide (q.x=N)
     else stripOK a d N k l q s qs ss)
  | _,_ => false

structure Strip (a d N k l : ℤ) (p r : Entry) (ps rs : List Entry) (W : Field) : Prop where
  xPos : (p.x:ℝ) < N
  yPos : (k:ℝ) < l
  good : On a d W p.x N k l
  south : ∀ x : ℝ, p.x ≤ x → x ≤ N → W x k = trace p ps x
  north : ∀ x : ℝ, p.x ≤ x → x ≤ N → W x l = trace r rs x
  left : ∀ y : ℝ, k ≤ y → y ≤ l → W p.x y = blend p.z.toPair r.z.toPair (coord k l y)
  right : ∀ y : ℝ, k ≤ y → y ≤ l →
    W N y = blend (last p ps).toPair (last r rs).toPair (coord k l y)

variable {a d N k l : ℤ} {p q r s : Entry} {ps qs rs ss : List Entry}

private theorem lastCell (ex : p.x = r.x) (ex' : q.x = s.x)
    (hb : box a d p.x q.x k l p.z q.z r.z s.z = true) :
    ∃ W, Strip a d q.x k l p r [q] [s] W := by
  obtain ⟨hi,hk,_⟩ := box_sound hb .A
  refine ⟨cell p.x q.x k l p.z q.z r.z s.z,hi,hk,
    (fun m => (box_sound hb m).2.2),?_,?_,?_,?_⟩
  · intro x e₁ e₂
    unfold cell
    rw [coord_start, bottom _ _ _ _ (coord_range hi e₁ e₂).2, trace, if_pos e₂]
  · intro x e₁ e₂
    unfold cell
    rw [coord_end hk, top _ _ _ _ (coord_range hi e₁ e₂).1, trace, ← ex', ← ex, if_pos e₂]
  · intro y e₁ e₂
    unfold cell
    rw [coord_start, west _ _ _ _ (coord_range hk e₁ e₂).2]
  · intro y e₁ e₂
    unfold cell
    rw [coord_end hi, east _ _ _ _ (coord_range hk e₁ e₂).1]
    rfl

private theorem prependCell (had : a ≤ d) (ex : p.x=r.x) (ex' : q.x=s.x)
    (hb : box a d p.x q.x k l p.z q.z r.z s.z = true)
    {T : Field} (st : Strip a d N k l q s qs ss T) :
    ∃ W, Strip a d N k l p r (q::qs) (s::ss) W := by
  obtain ⟨hi,hk,_⟩ := box_sound hb .A
  let B := cell p.x q.x k l p.z q.z r.z s.z
  let W : Field := fun x y => if x ≤ q.x then B x y else T x y
  refine ⟨W,hi.trans st.xPos,hk,?_,?_,?_,?_,?_⟩
  · intro m
    have had' : (a:ℝ) ≤ d := by exact_mod_cast had
    apply safe_glue (e := q.x) (law_strict had' (by norm_num : (0:ℝ) ≤ 63) m)
      (continuous_law _ _ _ _)
    · exact (box_sound hb m).2.2.congr (by
        intro x y _ h _ _
        simp only [W,if_pos h,B])
    · apply (st.good m).congr
      intro x y h _ j j'
      dsimp [W]
      split
      · rename_i g
        rw [le_antisymm g h,st.left _ j j']
        unfold B cell
        rw [coord_end hi,east _ _ _ _ (coord_range hk j j').1]
      · rfl
  · intro x i j
    rw [trace]
    dsimp only [W]
    split
    · rename_i h
      unfold B cell
      rw [coord_start,bottom _ _ _ _ (coord_range hi i h).2]
    · rename_i h
      exact st.south x (le_of_not_ge h) j
  · intro x i j
    rw [trace, ← ex', ← ex]
    dsimp only [W]
    split
    · rename_i h
      unfold B cell
      rw [coord_end hk,top _ _ _ _ (coord_range hi i h).1]
    · rename_i h
      exact st.north x (le_of_not_ge h) j
  · intro y i j
    simp only [W,if_pos hi.le,B,cell,coord_start]
    exact west _ _ _ _ (coord_range hk i j).2
  · intro y i j
    simp only [W,if_neg (not_le.mpr st.xPos),last]
    exact st.right y i j

theorem strip_sound (had : a ≤ d) (h : stripOK a d N k l p r ps rs = true) :
    ∃ W, Strip a d N k l p r ps rs W := by
  induction ps generalizing p r rs with
  | nil => cases rs <;> simp [stripOK] at h
  | cons q qs ih =>
    cases rs with
    | nil => simp [stripOK] at h
    | cons s ss =>
      rw [stripOK] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨h₁,h₂⟩,hb⟩,ht⟩ := h
      cases qs with
      | nil =>
        simp at ht
        obtain ⟨rfl,rfl⟩ := ht
        exact lastCell h₁ h₂ hb
      | cons u us =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false] at ht
        obtain ⟨T,st⟩ := ih ht
        exact prependCell had h₁ h₂ hb st

end
end Diode.Aux

