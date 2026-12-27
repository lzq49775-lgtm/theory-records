import Rim

/-! Ordered sides of a front. The left list is stored in reverse order.
When a triangle is attached between A and C, the other arcs can touch
it only at those two vertices, where the Bernstein data already agree. -/
namespace Diode.Cubic
noncomputable section
open Aux Set

inductive West : Vertex → List Arc → Prop
  | start (v) : West v []
  | push {e : Arc} {es} : e.l.rank < e.r.rank → West e.l es → West e.r (e::es)

inductive East : Vertex → List Arc → Prop
  | start (v) : East v []
  | push {e : Arc} {es} : e.l.rank < e.r.rank → East e.r es → East e.l (e::es)

def LineOK (N : ℤ) (W : Field) (R : Set Pair) (es : List Arc) :=
  ∀ e ∈ es, Rim N W R e

variable {es : List Arc} {v : Vertex} {e : Arc} {s : ℝ} {f : Facet}
  {N : ℤ} {W Z : Field} {R : Set Pair}

theorem Arc.starting (e : Arc) : e.atPoint 0 = e.l.pos ∧ e.paint 0 = e.l.z.toPair := by
  simp [Arc.atPoint,line,blend,Arc.paint,bez_first]

theorem Arc.ending (e : Arc) : e.atPoint 1 = e.r.pos ∧ e.paint 1 = e.r.z.toPair := by
  refine ⟨?_,bez_last ..⟩
  apply Prod.ext <;> simp [Arc.atPoint,line,blend]

theorem Arc.project (e : Arc) (s : ℝ) : πx (e.atPoint s) =
    (e.l.rank:ℝ) + ((e.r.rank:ℝ)-e.l.rank)*s := by
  simp only [Arc.atPoint,project_line,vertex_rank]

theorem West.endpoints (h : West v es) (he : e ∈ es) (hs : s ∈ Icc (0:ℝ) 1) :
    πx (e.atPoint s) < v.rank ∨ (e.atPoint s = v.pos ∧ e.paint s = v.z.toPair) := by
  induction h with
  | start => simp at he
  | @push g gs hl _ ih =>
    have hv : (g.l.rank:ℝ) < g.r.rank := by exact_mod_cast hl
    rcases List.mem_cons.mp he with eq|hem
    · subst e
      rcases hs.2.eq_or_lt with eq|ht
      · rw [eq]; exact Or.inr g.ending
      · left
        rw [g.project]
        linarith only [mul_pos (sub_pos.mpr hv) (sub_pos.mpr ht)]
    · left
      rcases ih hem with h|h
      · exact h.trans hv
      · rw [h.1,vertex_rank];exact hv

theorem East.endpoints (h : East v es) (he : e ∈ es) (hs : s ∈ Icc (0:ℝ) 1) :
    (v.rank:ℝ) < πx (e.atPoint s) ∨ (e.atPoint s = v.pos ∧ e.paint s = v.z.toPair) := by
  induction h with
  | start => simp at he
  | @push g gs hl _ ih =>
    have hv : (g.l.rank:ℝ) < g.r.rank := by exact_mod_cast hl
    rcases List.mem_cons.mp he with eq|hem
    · subst e
      rcases hs.1.eq_or_lt with eq|ht
      · rw [← eq];exact Or.inr g.starting
      · left
        rw [g.project]
        exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hv) ht)
    · left
      rcases ih hem with h|h
      · exact hv.trans h
      · rw [h.1,vertex_rank];exact hv

theorem west_cons : West v (e::es) ↔ v = e.r ∧ e.l.rank < e.r.rank ∧ West e.l es := by
  constructor
  · intro h
    cases h with | push a b => exact ⟨rfl,a,b⟩
  · rintro ⟨rfl,a,b⟩
    exact West.push a b

theorem east_cons : East v (e::es) ↔ v = e.l ∧ e.l.rank < e.r.rank ∧ East e.r es := by
  constructor
  · intro h
    cases h with | push a b => exact ⟨rfl,a,b⟩
  · rintro ⟨rfl,a,b⟩
    exact East.push a b

theorem line_cons : LineOK N W R (e::es) ↔ Rim N W R e ∧ LineOK N W R es := by
  simp [LineOK]

theorem Painted.left (p : Painted Z f) :
    f.map (0,0) = f.A.pos ∧ Z f.A.pos.1 f.A.pos.2 = f.A.z.toPair := by
  have q := p (0,0) ⟨le_rfl,le_rfl,by norm_num⟩
  have e : f.map (0,0) = f.A.pos := by simp [Facet.map,mix]
  rw [e,Net.edgeAB,bez_first] at q
  exact ⟨e,q⟩

theorem Painted.right (p : Painted Z f) :
    f.map (0,1) = f.C.pos ∧ Z f.C.pos.1 f.C.pos.2 = f.C.z.toPair := by
  have q := p (0,1) ⟨le_rfl,zero_le_one,by norm_num⟩
  have e : f.map (0,1) = f.C.pos := by
    apply Prod.ext <;> simp [Facet.map,mix]
  rw [e,Net.edgeAC,bez_last] at q
  exact ⟨e,q⟩

theorem Guard.enlarge {z c : Pair} (g : Guard N W R z c)
    (keep : ∀ z ∈ R, Z z.1 z.2 = W z.1 z.2)
    (ht : ∀ p, simplex p → πx (f.map p) = πx z →
       f.map p = z ∧ Z z.1 z.2 = c) :
    Guard N Z (R ∪ f.zone) z c := by
  constructor
  · rintro q (h|⟨p,hp,rfl⟩) he
    · exact g.bound q h he
    · exact le_of_eq (congrArg Prod.snd (ht p hp he).1)
  · rintro (h|⟨p,hp,eq⟩)
    · rw [keep z h,g.color h]
    · exact (ht p hp (congrArg πx eq)).2
  · exact fun p a b c => Or.inl (g.fill p a b c)

theorem West.keep (h : West f.A es) (hs : Sweepable f) (pw : Painted Z f)
    (eq : ∀ z ∈ R, Z z.1 z.2 = W z.1 z.2) (g : LineOK N W R es) :
    LineOK N Z (R ∪ f.zone) es := by
  intro e he s ht
  apply (g e he s ht).enlarge eq
  intro p hp r
  rcases h.endpoints he ht with t|⟨t,u⟩
  · exact False.elim ((not_lt.mpr (hs.shadow hp).1) (r.trans_lt t))
  · rw [t,vertex_rank] at r
    rw [hs.minimal hp r,t,u]
    exact pw.left

theorem East.keep (h : East f.C es) (hs : Sweepable f) (pw : Painted Z f)
    (eq : ∀ z ∈ R, Z z.1 z.2 = W z.1 z.2) (g : LineOK N W R es) :
    LineOK N Z (R ∪ f.zone) es := by
  intro e he s ht
  apply (g e he s ht).enlarge eq
  intro p hp r
  rcases h.endpoints he ht with t|⟨t,u⟩
  · exact False.elim ((not_lt.mpr (hs.shadow hp).2) (t.trans_eq r.symm))
  · rw [t,vertex_rank] at r
    rw [hs.maximal hp r,t,u]
    exact pw.right

end
end Diode.Cubic

