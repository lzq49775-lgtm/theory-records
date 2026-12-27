import Equality

/-! An arbitrary graph attaining the integral bound contains enough
saturated intervals to realise that same ratio by a chain of no greater
size. No assumption on current signs or connectedness of unused rods. -/
namespace Diode.Bands
noncomputable section
variable {ι V : Type} {d : Table ι} {R f r x X : ℝ} {a b : V}
variable {u v : V → ℝ} {es : List (Rod ι V)}

private theorem cover {E : Type} {K : ι → ℝ → ℝ} {g : ℝ → ℝ} {L : ℝ}
    (right : E → ℝ) (label : E → ι) (n : ℕ) (l : List E)
    (size : l.length ≤ n) (o : x < L)
    (hcov : ∀ z, x ≤ z → z < L → ∃ i ∈ l, z < right i ∧ right i ≤ L ∧
      field K g R (label i) z=field K g R (label i) (right i)) :
    ∃ q, q ≤ n ∧ Trace K g R q x L := by
  induction n generalizing x l with
  | zero =>
    obtain ⟨i,hi,_⟩ := hcov x le_rfl o
    have : l=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    simp [this] at hi
  | succ n ih =>
    obtain ⟨i,hi,t,a,k⟩ := hcov x le_rfl o
    have w := Trace.seg (label i) t k
    rcases a.eq_or_lt with e|e
    · rw [e] at w;exact ⟨1,by omega,w⟩
    obtain ⟨p,q,eq⟩ := List.append_of_mem hi
    have sz : (p++q).length ≤ n := by
      rw [eq] at size
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    have t' : ∀ z, right i ≤ z → z < L → ∃ j ∈ p++q, z < right j ∧ right j ≤ L ∧
        field K g R (label j) z=field K g R (label j) (right j) := by
      intro z hx hz
      obtain ⟨j,hj,o,b,c⟩ := hcov z (t.le.trans hx) hz
      refine ⟨j,?_,o,b,c⟩
      rw [eq,List.mem_append,List.mem_cons] at hj
      rw [List.mem_append]
      rcases hj with h|h|h
      · exact Or.inl h
      · subst j;exact ((not_le.mpr o) hx).elim
      exact Or.inr h
    obtain ⟨b,c,l⟩ := ih (p++q) sz e t'
    exact ⟨1+b,by omega,.join w l⟩

namespace Table
theorem State.cut (s : d.State a b u v es f r) (hf : 0 < f)
    (P : V → Prop) (ha : ¬P a) (hb : P b) :
    ∃ e ∈ es, (P e.a ∧ ¬P e.b) ∨ (P e.b ∧ ¬P e.a) := by
  classical
  let φ : V → ℝ := fun i => if P i then 1 else 0
  by_contra h
  have flat : ∀ e ∈ es, φ e.a=φ e.b := by
    intro e he
    unfold φ
    by_cases c : P e.a <;> by_cases t : P e.b
    · simp [c,t]
    · exact (h ⟨e,he,Or.inl ⟨c,t⟩⟩).elim
    · exact (h ⟨e,he,Or.inr ⟨t,c⟩⟩).elim
    simp [c,t]
  have zero (l : List (Rod ι V)) (ok : ∀ e ∈ l, φ e.a=φ e.b) :
      d.form u φ l=0 := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [form,ok e (List.mem_cons_self ..),sub_self,mul_zero,zero_add]
      exact ih (fun z p => ok z (List.mem_cons_of_mem _ p))
  have q := zero es flat
  rw [s.forward] at q
  simp [φ,ha,hb] at q
  exact hf.ne' q

end Table
namespace Envelope
variable (e : Envelope d R)

def curve (x : ℝ) := e.B.symm (e.B d.L-(e.U x-e.U 0)/R)

theorem curveEq (x y : ℝ) : e.curve x=y ↔ e.pot x y=e.pot 0 d.L := by
  rw [← e.B.injective.eq_iff,curve,OrderIso.apply_symm_apply]
  unfold pot
  constructor
  · intro h
    have p := congrArg (fun z => R*z) h
    dsimp only at p
    rw [mul_sub,mul_div_cancel₀ _ e.pos.ne'] at p
    linarith only [p]
  intro h
  apply mul_left_cancel₀ e.pos.ne'
  rw [mul_sub,mul_div_cancel₀ _ e.pos.ne']
  linarith only [h]

theorem start : e.curve 0=d.L := (e.curveEq _ _).mpr rfl
theorem finish : e.curve d.L=0 := by
  rw [e.curveEq]
  unfold pot;linarith only [e.total]

theorem desc (o : x < X) : e.curve X < e.curve x :=
  e.B.symm.strictMono (sub_lt_sub_left
    (div_lt_div_of_pos_right (sub_lt_sub_right (e.U.strictMono o) _) e.pos) _)

theorem wall (m : ι) (hx : 0 ≤ x) (o : x ≤ X) (hX : X ≤ d.L) :
    field d.K e.curve R m X ≤ field d.K e.curve R m x := by
  have anti : Antitone e.curve := (show StrictAnti e.curve from fun _ _ => e.desc).antitone
  have p := e.top m hx o hX
  have q := e.base m (e.finish.ge.trans (anti hX)) (anti o) ((anti hx).trans_eq e.start)
  have a := (e.curveEq x _).mp rfl
  have b := (e.curveEq X _).mp rfl
  unfold pot at a b
  apply le_of_mul_le_mul_left _ (e.cp m)
  unfold field
  linarith only [p,mul_le_mul_of_nonneg_left q e.pos.le,a,b]

private theorem segment (m : ι) {z y Y : ℝ}
    (lo : 0 ≤ x) (hi : X ≤ d.L) (l : x ≤ z) (u : z < X)
    (g : e.pot x y=e.pot X Y) (v : e.pot X Y=e.pot 0 d.L)
    (k : d.K m x+R*d.K m y=d.K m X+R*d.K m Y) :
    field d.K e.curve R m z=field d.K e.curve R m X := by
  have h : field d.K e.curve R m x=field d.K e.curve R m X := by
    unfold field
    rw [(e.curveEq _ _).mpr (g.trans v),(e.curveEq _ _).mpr v,k]
  exact le_antisymm ((e.wall m lo l (u.le.trans hi)).trans_eq h)
    (e.wall m (lo.trans l) u.le hi)

include e in
theorem extract (s : d.State a b u v es f r) (hf : 0 < f) (eq : f=R*r) :
    ∃ p, p ≤ es.length ∧ Sized d.K false p 0 d.L d.L 0 R 1 := by
  let top := fun k : Rod ι V => max (u k.a) (u k.b)
  have hit (x : ℝ) (l : 0 ≤ x) (r : x < d.L) :
      ∃ k ∈ es, x < top k ∧ top k ≤ d.L ∧
      field d.K e.curve R k.m x=field d.K e.curve R k.m (top k) := by
    let P := fun i => e.pot (u i) (v i)=e.pot 0 d.L ∧ x < u i
    have initial : ¬ P a := fun t => (not_lt.mpr l) (t.2.trans_eq s.data.1)
    have final : P b := by
      unfold P
      rw [s.data.2.1,s.data.2.2.2]
      exact ⟨(e.curveEq _ _).mp e.finish,r⟩
    obtain ⟨k,hk,c⟩ := s.cut hf P initial final
    obtain ⟨g,q⟩ := (e.sum s).2 eq k hk
    have p := s.within k.a
    have t := s.within k.b
    refine ⟨k,hk,?_⟩
    unfold top
    rcases c with ⟨⟨h,o⟩,neg⟩|⟨⟨h,o⟩,neg⟩
    · have b : u k.b ≤ x := le_of_not_gt (fun z => neg ⟨g.symm.trans h,z⟩)
      rw [max_eq_left (b.trans o.le)]
      exact ⟨o,p.2.1,e.segment k.m t.1 p.2.1 b o g.symm h q.symm⟩
    have a : u k.a ≤ x := le_of_not_gt (fun z => neg ⟨g.trans h,z⟩)
    rw [max_eq_right (a.trans o.le)]
    exact ⟨o,t.2.1,e.segment k.m p.1 t.2.1 a o g h q⟩
  obtain ⟨p,h,t⟩ := cover top Rod.m es.length es le_rfl d.Lpos hit
  have w := t.realise d.strict (fun _ _ _ o _ => e.desc o)
  rw [e.start,e.finish] at w
  exact ⟨p,h,w⟩

include e in
theorem compress (s : d.State a b u v es f r) (hf : 0 < f) (hr : 0 < r)
    (h : ratio f r=R) :
    ∃ p, p ≤ es.length ∧ Sized d.K false p 0 d.L d.L 0 R 1 := by
  unfold ratio at h
  rcases le_total f r with q|q
  · rw [max_eq_right q,min_eq_left q,div_eq_iff hf.ne'] at h
    exact e.extract s.swap hr h
  rw [max_eq_left q,min_eq_right q,div_eq_iff hr.ne'] at h
  exact e.extract s hf h

end Envelope
end
end Diode.Bands

