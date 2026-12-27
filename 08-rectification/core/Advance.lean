import Flanks

/-! Verified operations on the interface between the processed and
unprocessed parts of the square.  Both insertion and deletion replace
a chain by another chain with exactly the same endpoints. -/
namespace Diode.Cubic
noncomputable section
open Aux Set

structure Front where
  west : List Arc
  focus : Vertex
  east : List Arc
  deriving DecidableEq

structure Stable (a d N : ℤ) (H : Pair) (s : Front) : Prop where
  left : West s.focus s.west
  right : East s.focus s.east
  area : ∃ (W : Field) (R : Set Pair), Tiled a d W R ∧ ((N:ℝ),0) ∈ R ∧ W N 0 = H ∧
    LineOK N W R s.west ∧ LineOK N W R s.east

variable {a d N : ℤ} {H : Pair} {ls rs : List Arc} {v : Vertex} {f : Facet} {e : Arc}

theorem Stable.next (s : Stable a d N H ⟨ls,v,e::rs⟩) :
    Stable a d N H ⟨e::ls,e.r,rs⟩ := by
  obtain ⟨l,r,W,R,h,p,q,bl,br⟩ := s
  obtain ⟨rfl,i,r'⟩ := east_cons.mp r
  exact ⟨West.push i l,r',W,R,h,p,q,line_cons.mpr ⟨(line_cons.mp br).1,bl⟩,(line_cons.mp br).2⟩

theorem Stable.prev (s : Stable a d N H ⟨e::ls,v,rs⟩) :
    Stable a d N H ⟨ls,e.l,e::rs⟩ := by
  obtain ⟨l,r,W,R,h,p,q,bl,br⟩ := s
  obtain ⟨rfl,i,l'⟩ := west_cons.mp l
  exact ⟨l',East.push i r,W,R,h,p,q,(line_cons.mp bl).2,line_cons.mpr ⟨(line_cons.mp bl).1,br⟩⟩

theorem Stable.up (s : Stable a d N H ⟨ls,v,f.AC::rs⟩)
    (o : f.A.rank < f.B.rank ∧ f.B.rank < f.C.rank ∧ 0 < f.det) (g : f.ok a d = true) :
    Stable a d N H ⟨ls,v,f.AB::f.BC::rs⟩ := by
  have pos : (0:ℝ) < f.det := by exact_mod_cast o.2.2
  have sw : Sweepable f := ⟨by exact_mod_cast o.1,by exact_mod_cast o.2.1,pos.ne'⟩
  obtain ⟨l,r,W,R,h,p,q,bl,br⟩ := s
  obtain ⟨rfl,_,r'⟩ := east_cons.mp r
  obtain ⟨c,b⟩ := line_cons.mp br
  obtain ⟨Z,til,pw,eq,t⟩ := (sw.rise pos).extend sw (base_iff.mpr c) h g
  have hc := fork_iff.mp t
  refine ⟨l,East.push (e:=f.AB) o.1 (East.push (e:=f.BC) o.2.1 r'),Z,R ∪ f.zone,til,Or.inl p,?_,
    West.keep l sw pw eq bl,line_cons.mpr ⟨hc.1,line_cons.mpr ⟨hc.2,East.keep r' sw pw eq b⟩⟩⟩
  exact (eq _ p).trans q

theorem Stable.down (s : Stable a d N H ⟨ls,v,f.AB::f.BC::rs⟩)
    (o : f.A.rank < f.B.rank ∧ f.B.rank < f.C.rank ∧ f.det < 0) (g : f.ok a d = true) :
    Stable a d N H ⟨ls,v,f.AC::rs⟩ := by
  have neg : (f.det:ℝ) < 0 := by exact_mod_cast o.2.2
  have sw : Sweepable f := ⟨by exact_mod_cast o.1,by exact_mod_cast o.2.1,neg.ne⟩
  obtain ⟨l,r,W,R,h,p,q,bl,br⟩ := s
  obtain ⟨rfl,_,r'⟩ := east_cons.mp r
  obtain ⟨_,_,r''⟩ := east_cons.mp r'
  obtain ⟨c,t⟩ := line_cons.mp br
  obtain ⟨c',b⟩ := line_cons.mp t
  obtain ⟨Z,til,pw,eq,t⟩ := (sw.fall neg).extend sw (fork_iff.mpr ⟨c,c'⟩) h g
  refine ⟨l,East.push (e:=f.AC) (o.1.trans o.2.1) r'',Z,R ∪ f.zone,til,Or.inl p,?_,
    West.keep l sw pw eq bl,line_cons.mpr ⟨base_iff.mp t,East.keep r'' sw pw eq b⟩⟩
  exact (eq _ p).trans q

inductive Op where
  | prev
  | next
  | up (f : Facet)
  | down (f : Facet)

def tick (a d : ℤ) : Op → Front → Option Front
  | .prev, ⟨e::ls,_,rs⟩ => some ⟨ls,e.l,e::rs⟩
  | .next, ⟨ls,_,e::rs⟩ => some ⟨e::ls,e.r,rs⟩
  | .up t, ⟨ls,v,e::rs⟩ =>
    if e=t.AC ∧ (t.A.rank < t.B.rank ∧ t.B.rank < t.C.rank ∧ 0<t.det) ∧ t.ok a d = true
    then some ⟨ls,v,t.AB::t.BC::rs⟩ else none
  | .down t, ⟨ls,v,e::e'::rs⟩ =>
    if e=t.AB ∧ e'=t.BC ∧ (t.A.rank < t.B.rank ∧ t.B.rank < t.C.rank ∧ t.det<0) ∧
      t.ok a d = true
    then some ⟨ls,v,t.AC::rs⟩ else none
  | _,_ => none

variable {s t u : Front} {op : Op} {ops more : List Op}

theorem tick_sound (h : Stable a d N H s) (k : tick a d op s = some t) : Stable a d N H t := by
  obtain ⟨ls,v,rs⟩ := s
  cases op with
  | prev =>
    cases ls with
    | nil => simp [tick] at k
    | cons e l => rw [tick] at k; cases k; exact h.prev
  | next =>
    cases rs with
    | nil => simp [tick] at k
    | cons e l => rw [tick] at k; cases k; exact h.next
  | up f =>
    cases rs with
    | nil => simp [tick] at k
    | cons e l =>
      rw [tick] at k
      split at k
      · rename_i b
        obtain ⟨rfl,o,g⟩ := b
        cases k
        exact h.up o g
      · contradiction
  | down f =>
    cases rs with
    | nil => simp [tick] at k
    | cons e l =>
      cases l with
      | nil => simp [tick] at k
      | cons e' r =>
        rw [tick] at k
        split at k
        · rename_i b
          obtain ⟨rfl,rfl,o,g⟩ := b
          cases k
          exact h.down o g
        · contradiction

def run (a d : ℤ) (s : Front) : List Op → Option Front
  | [] => some s
  | o::l => (tick a d o s).bind (fun z => run a d z l)

theorem run_sound (h : Stable a d N H s) (k : run a d s ops = some t) : Stable a d N H t := by
  induction ops generalizing s with
  | nil => cases k;exact h
  | cons o l ih =>
    rw [run] at k
    cases ht : tick a d o s with
    | none => rw [ht] at k;contradiction
    | some z =>
      rw [ht] at k
      exact ih (tick_sound h ht) k

theorem then_run (h : run a d s ops = some t) (g : run a d t more = some u) :
    run a d s (ops ++ more) = some u := by
  induction ops generalizing s with
  | nil => cases h;exact g
  | cons o l ih =>
    rw [run] at h
    rw [List.cons_append,run]
    cases ht : tick a d o s with
    | none => rw [ht] at h;contradiction
    | some z =>
      rw [ht] at h
      exact ih h

end
end Diode.Cubic

