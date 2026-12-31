import DualLaw
/- Weak terminal actions in Table.form, using a single multiplier in both states.
   Uses v1.1.0 ThreeFinite for conversion from ambient to finite vertex types. -/
namespace Diode.Dual
noncomputable section
open Bands Filter Topology
abbrev Pt := ℝ × ℝ
abbrev Tst := Pt → ℝ
abbrev Tr := Tst → ℝ
abbrev Edge := Rod Bool Pt
def O (n : ℕ) : Pt := (0,L n)
def H (n : ℕ) : Pt := (L n,0)
def turn (n : ℕ) (X : Pt) : Pt := (L n-X.1,L n-X.2)
def InBox (n : ℕ) (X : Pt) := 0 ≤ X.1 ∧ X.1 ≤ L n ∧ 0 ≤ X.2 ∧ X.2 ≤ L n
def flow (X Y : Pt) (f : ℝ) : Tr := fun φ => f*(φ Y-φ X)
def Realizes (n : ℕ) (t z : ℝ) (s : Bool) (U V : Tr) :=
  ∃ es : List Edge, (∀ e ∈ es, InBox n e.a ∧ InBox n e.b ∧ 0 < e.w) ∧
    (∀ φ, (tab n t z s).form Prod.fst φ es = U φ) ∧
    (∀ φ, (tab n t z s).form Prod.snd φ es = -V φ)
def Link (n : ℕ) (t z : ℝ) (s : Bool) (X Y : Pt) (f r : ℝ) :=
  Realizes n t z s (flow X Y f) (flow X Y r)
variable {s : Bool} {n : ℕ} {t z f r : ℝ} {U V P Q : Tr} {X Y Z : Pt}
theorem Realizes.eqv (a : Realizes n t z s U V) (u : ∀ φ, U φ = P φ)
    (v : ∀ φ, V φ = Q φ) : Realizes n t z s P Q := by
  rw [← funext u,← funext v];exact a

theorem Realizes.add (a : Realizes n t z s U V) (b : Realizes n t z s P Q) :
    Realizes n t z s (fun φ => U φ+P φ) (fun φ => V φ+Q φ) := by
  obtain ⟨es,h,F,R⟩ := a
  obtain ⟨gs,k,G,S⟩ := b
  have aux (x φ : Tst) (l : List Edge) : (tab n t z s).form x φ (l++gs) =
      (tab n t z s).form x φ l + (tab n t z s).form x φ gs := by
    induction l with
    | nil => simp [Table.form]
    | cons e l ih => simp [Table.form,ih,add_assoc]
  exact ⟨es++gs,fun e he => (List.mem_append.mp he).elim (h e) (k e),
    fun φ => by rw [aux,F,G],fun φ => by rw [aux,R,S];ring⟩

theorem Link.series (a : Link n t z s X Y f r) (b : Link n t z s Y Z f r) :
    Link n t z s X Z f r := by
  apply (Realizes.add a b).eqv <;> intro φ <;> unfold flow <;> ring

def dx (n : ℕ) (t z : ℝ) (s : Bool) (X Y : Pt) (m : Bool) := K n t z s m Y.1-K n t z s m X.1
def dy (n : ℕ) (t z : ℝ) (s : Bool) (X Y : Pt) (m : Bool) := K n t z s m X.2-K n t z s m Y.2

theorem single (a : InBox n X) (b : InBox n Y) (m : Bool) (w : ℝ)
    (p : 0 < w) : Link n t z s X Y (w*dx n t z s X Y m) (w*dy n t z s X Y m) := by
  refine ⟨[⟨X,Y,m,w⟩],?_,?_,?_⟩
  · intro e he;rw [List.mem_singleton] at he;subst e; exact ⟨a,b,p⟩
  · intro φ; simp [Table.form,flow,dx,K]
  · intro φ; simp [Table.form,flow,dy,K];ring

theorem mix (a : InBox n X) (b : InBox n Y) (o : Y.2 < X.2) (hr : 0 < r)
    (l u : Bool) (h : dx n t z s X Y l*r < f*dy n t z s X Y l)
    (k : f*dy n t z s X Y u < dx n t z s X Y u*r) : Link n t z s X Y f r := by
  let A₁ := dx n t z s X Y l
  let A₂ := dx n t z s X Y u
  let B₁ := dy n t z s X Y l
  let B₂ := dy n t z s X Y u
  have l₁ : 0 < B₁ := sub_pos.mpr ((tab n t z s).strict l o)
  have l₂ : 0 < B₂ := sub_pos.mpr ((tab n t z s).strict u o)
  change A₁*r < f*B₁ at h
  change f*B₂ < A₂*r at k
  have hp : 0 < A₂*B₁-A₁*B₂ := by
    apply pos_of_mul_pos_left _ hr.le
    linarith only [mul_lt_mul_of_pos_right h l₂,mul_lt_mul_of_pos_right k l₁]
  let a₀ := (A₂*r-f*B₂)/(A₂*B₁-A₁*B₂)
  let v := (f*B₁-A₁*r)/(A₂*B₁-A₁*B₂)
  have es : a₀*A₁+v*A₂ = f := by unfold a₀ v;field_simp;ring
  have er : a₀*B₁+v*B₂ = r := by unfold a₀ v;field_simp;ring
  have g := Realizes.add (single (t:=t) (z:=z) (s:=s) a b l a₀ (div_pos (sub_pos.mpr k) hp))
    (single a b u v (div_pos (sub_pos.mpr h) hp))
  apply g.eqv
  · intro φ;unfold flow;rw [← es];dsimp only [A₁,A₂];ring
  · intro φ;unfold flow;rw [← er];dsimp only [B₁,B₂];ring

def rev (n : ℕ) (e : Edge) : Edge := ⟨turn n e.b,turn n e.a,e.m,e.w⟩
theorem InBox.turn_in (a : InBox n X) : InBox n (turn n X) := by
  obtain ⟨_,_,_,_⟩ := a
  simp only [turn,InBox]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Realizes.mirror (a : Realizes n t z s U V) (g : Good t z) :
    Realizes n t z (!s) (fun φ => -U (φ ∘ turn n)) (fun φ => -V (φ ∘ turn n)) := by
  obtain ⟨es,he,hf,hr⟩ := a
  have eq (m : Bool) (x : ℝ) (h : 0 ≤ x ∧ x ≤ L n) :
      K n t z (!s) m (L n-x) = K n t z (!s) m (L n) - K n t z s m x := by
    have p := revDrop s g m le_rfl h.1 h.2
    rw [sub_zero,zeroK,sub_zero] at p
    linarith only [p]
  unfold K at eq
  have aux (x : Tst) (p : ∀ P, InBox n P → 0 ≤ x P ∧ x P ≤ L n)
      (ts : ∀ P, x (turn n P)=L n-x P) (φ : Tst) (l : List Edge)
      (hl : ∀ e ∈ l, InBox n e.a ∧ InBox n e.b ∧ 0 < e.w) :
      (tab n t z (!s)).form x φ (l.map (rev n)) = -(tab n t z s).form x (φ ∘ turn n) l := by
    induction l with
    | nil => simp [Table.form]
    | cons e l ih =>
      obtain ⟨u,v,_⟩ := hl e (List.mem_cons_self ..)
      simp only [List.map_cons,Table.form,ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)),
        rev,ts,Function.comp_apply]
      rw [eq e.m _ (p e.a u),eq e.m _ (p e.b v)]
      ring
  refine ⟨es.map (rev n),?_,?_,?_⟩
  · intro e h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    obtain ⟨u,v,w⟩ := he d hd
    exact ⟨v.turn_in,u.turn_in,w⟩
  · intro φ;rw [aux _ (fun _ h => ⟨h.1,h.2.1⟩) (fun _ => rfl) _ _ he,hf]
  · intro φ;rw [aux _ (fun _ h => h.2.2) (fun _ => rfl) _ _ he,hr]

theorem finish (hf : 0 < f) (hr : 0 < r) (a : Link n t z s (O n) (H n) f r) :
    Three.FiniteCore.Physical (tab n t z s) f r := by
  apply (Three.FiniteCore.network_iff ..).mp
  obtain ⟨es,h,u,v⟩ := a
  have lp : 0 ≤ L n := by unfold L;positivity
  let c := fun x : ℝ => max 0 (min x (L n))
  have range (x : ℝ) : 0 ≤ c x ∧ c x ≤ L n :=
    ⟨le_max_left ..,max_le lp (min_le_right ..)⟩
  have cg (x φ : Tst) (p : ∀ P, InBox n P → 0 ≤ x P ∧ x P ≤ L n)
      (l : List Edge) (hl : ∀ e ∈ l, InBox n e.a ∧ InBox n e.b ∧ 0 < e.w) :
      (tab n t z s).form (c ∘ x) φ l = (tab n t z s).form x φ l := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      obtain ⟨i,j,_⟩ := hl e (List.mem_cons_self ..)
      rw [Table.form,Table.form,ih (fun e h => hl e (List.mem_cons_of_mem _ h))]
      simp only [Function.comp_apply,c,min_eq_left (p _ i).2,min_eq_left (p _ j).2,
        max_eq_right (p _ i).1,max_eq_right (p _ j).1]
  refine ⟨hf,hr,Pt,O n,H n,c ∘ Prod.fst,c ∘ Prod.snd,es,?_,?_,fun e he => (h e he).2.2,?_,?_⟩
  · rw [len]; simp [c,O,H,lp]
  · intro i;rw [len]; exact ⟨(range _).1,(range _).2,range _⟩
  · intro φ;rw [cg _ _ (fun _ h => ⟨h.1,h.2.1⟩) _ h,u];rfl
  · intro φ;rw [cg _ _ (fun _ h => h.2.2) _ h,v];unfold flow;ring

end
end Diode.Dual
