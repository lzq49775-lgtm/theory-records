import ThreeSup

/-! The ambient vertex type in Table.Network need not itself be finite.
We isolate the source component, delete self-loops and restrict the
vertex type, preserving the material table and both terminal currents. -/
namespace Diode.Three.FiniteCore
open Bands
noncomputable section
open scoped Classical

variable {ι V : Type} {d : Table ι} {f r : ℝ}

def Closed (es : List (Rod ι V)) (P : V → Prop) :=
  ∀ e ∈ es, (P e.a ↔ P e.b)

/-- No proper vertex set containing the source is closed under all rods. -/
def Connected (a : V) (es : List (Rod ι V)) :=
  ∀ P : V → Prop, P a → Closed es P → ∀ x, P x

def Physical (d : Table ι) (f r : ℝ) :=
  0 < f ∧ 0 < r ∧ ∃ (W : Type) (_ : Fintype W) (a b : W) (u v : W → ℝ)
    (es : List (Rod ι W)), a ≠ b ∧ (∀ e ∈ es, e.a ≠ e.b) ∧
    Connected a es ∧ d.State a b u v es f r

private def reach (a : V) (es : List (Rod ι V)) (x : V) :=
  ∀ P : V → Prop, P a → Closed es P → P x

private theorem source (a : V) (es : List (Rod ι V)) : reach a es a :=
  fun _ ha _ => ha

private theorem closedReach (a : V) (es : List (Rod ι V)) : Closed es (reach a es) := by
  intro e he
  exact ⟨fun h P ha c => (c e he).mp (h P ha c),
         fun h P ha c => (c e he).mpr (h P ha c)⟩

private theorem terminal {a b : V} {u v : V → ℝ} {es : List (Rod ι V)}
    (h : d.State a b u v es f r) (hf : 0 < f) : reach a es b := by
  intro P ha c
  let φ := fun x => if P x then (1:ℝ) else 0
  have zero : ∀ l : List (Rod ι V), Closed l P → d.form u φ l = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e l ih =>
      intro H
      have E : φ e.a = φ e.b := by simp only [φ,H e (List.mem_cons_self ..)]
      rw [Table.form,E,ih (fun k hk => H k (List.mem_cons_of_mem _ hk))]
      ring
  by_contra hb
  have z := (h.forward φ).symm.trans (zero es c)
  simp [φ,ha,hb,hf.ne'] at z

private def pr (a : V) (es : List (Rod ι V)) (x : V) : Subtype (reach a es) :=
  if hx : reach a es x then ⟨x,hx⟩ else ⟨a,source a es⟩

private theorem project {a x : V} {es : List (Rod ι V)} (h : reach a es x) :
    (pr a es x).val = x := by simp [pr,h]

private def finite (a : V) (es : List (Rod ι V)) : Fintype (Subtype (reach a es)) := by
  let L := a :: ((es.map Rod.a) ++ (es.map Rod.b))
  have c : Closed es (fun x => x ∈ L) := by
    intro e he
    have l : e.a ∈ es.map Rod.a := List.mem_map_of_mem he
    have k : e.b ∈ es.map Rod.b := List.mem_map_of_mem he
    simp [L,l,k]
  refine Fintype.ofList (L.map (pr a es)) ?_
  intro x
  exact List.mem_map.mpr ⟨x.val, x.property (fun y => y ∈ L) (List.mem_cons_self ..) c,
    Subtype.ext (project x.property)⟩

private def keep (a : V) (es : List (Rod ι V)) (e : Rod ι V) : Bool :=
  decide (reach a es e.a ∧ e.a ≠ e.b)

private def restrict (a : V) (es : List (Rod ι V)) (e : Rod ι V) :
    Rod ι (Subtype (reach a es)) := ⟨pr a es e.a,pr a es e.b,e.m,e.w⟩

private def trim (a : V) (es : List (Rod ι V)) :=
  (es.filter (keep a es)).map (restrict a es)

private theorem kept {a : V} {es : List (Rod ι V)} {e : Rod ι V}
    (h : e ∈ es) (p : reach a es e.a) (n : e.a ≠ e.b) :
    restrict a es e ∈ trim a es :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨h,by simp [keep,p,n]⟩)

private theorem connected (a : V) (es : List (Rod ι V)) :
    Connected (pr a es a) (trim a es) := by
  intro Q hq cl x
  have c : Closed es (fun y => reach a es y → Q (pr a es y)) := by
    intro e h
    by_cases n : e.a = e.b
    · simp only [n]
    have eq := closedReach a es e h
    exact ⟨fun g hb => (cl _ (kept h (eq.mpr hb) n)).mp (g (eq.mpr hb)),
           fun g ha => (cl _ (kept h ha n)).mpr (g (eq.mp ha))⟩
  have q := x.property _ (fun _ => hq) c x.property
  rwa [show pr a es x.val = x from Subtype.ext (project x.property)] at q

private theorem confined (a : V) (es : List (Rod ι V)) (u : V → ℝ)
    (φ : Subtype (reach a es) → ℝ) (d : Table ι) :
    d.form (fun x => u x.val) φ (trim a es) =
      d.form u (fun x => if reach a es x then φ (pr a es x) else 0) es := by
  let ψ := fun x => if reach a es x then φ (pr a es x) else 0
  suffices h : ∀ l : List (Rod ι V), (∀ e ∈ l, e ∈ es) →
      d.form (fun x => u x.val) φ ((l.filter (keep a es)).map (restrict a es)) =
        d.form u ψ l from h es (fun _ k => k)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
    intro sub
    have t := ih (fun i hi => sub _ (List.mem_cons_of_mem _ hi))
    have eq := closedReach a es e (sub _ (List.mem_cons_self ..))
    by_cases p : reach a es e.a
    · have q := eq.mp p
      by_cases n : e.a = e.b
      · have z : keep a es e = false := by simp [keep,n]
        simp [List.filter_cons,z,t,Table.form,n]
      · have z : keep a es e = true := by simp [keep,p,n]
        simp only [List.filter_cons,z,if_true,List.map_cons,Table.form,t]
        simp only [restrict,project p,project q,ψ,if_pos p,if_pos q]
    · have q := mt eq.mpr p
      have z : keep a es e = false := by simp [keep,p]
      simp [List.filter_cons,z,t,Table.form,ψ,p,q]


theorem network_iff (d : Table ι) (f r : ℝ) : d.Network f r ↔ Physical d f r := by
  constructor
  · rintro ⟨hf,hr,V,a,b,u,v,es,h⟩
    have ha := source a es
    have hb := terminal h hf
    have ne : a ≠ b := by
      intro e
      exact d.Lpos.ne (h.data.1.symm.trans ((congrArg u e).trans h.data.2.1))
    refine ⟨hf,hr,Subtype (reach a es),finite a es,pr a es a,pr a es b,
      fun x => u x.val,fun x => v x.val,trim a es,?_,?_,connected a es,?_⟩
    · intro he
      exact ne ((project ha).symm.trans ((congrArg Subtype.val he).trans (project hb)))
    · intro i hi
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
      obtain ⟨ek,z⟩ := List.mem_filter.mp he
      simp only [keep,decide_eq_true_eq] at z
      intro eq
      exact z.2 ((project z.1).symm.trans ((congrArg Subtype.val eq).trans
        (project ((closedReach a es e ek).mp z.1))))
    · constructor
      · simpa only [project ha,project hb] using h.data
      · exact fun x => h.within x.val
      · intro i hi
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
        exact h.positive _ (List.mem_filter.mp he).1
      · intro φ
        rw [confined a es u φ d,h.forward,if_pos ha,if_pos hb]
      · intro φ
        rw [confined a es v φ d,h.reverse,if_pos ha,if_pos hb]
  · rintro ⟨hf,hr,W,_,a,b,u,v,es,_,_,_,w⟩
    exact ⟨hf,hr,W,a,b,u,v,es,w⟩

theorem rates_eq (d : Table ι) :
    rates d = {q | ∃ f r, Physical d f r ∧ q = ratio f r} := by
  simp only [rates,network_iff]

theorem connected_witness (ε : ℝ) (h : 0 < ε) :
    ∃ (d : Table Material) (S f r : ℝ), d.N = 3 ∧ (∀ i, d.T i = i) ∧
      d.Optimal S ∧ 1 ≤ S ∧ S < 1+ε ∧ Physical d f r ∧
      3-ε < ratio f r / S ∧ ratio f r / S < 3 := by
  simpa only [network_iff] using witness ε h

end
end Diode.Three.FiniteCore

#print axioms Diode.Three.FiniteCore.network_iff
#print axioms Diode.Three.FiniteCore.rates_eq
#print axioms Diode.Three.FiniteCore.connected_witness
