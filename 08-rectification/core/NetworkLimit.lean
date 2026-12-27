import CountBands

/-!
A statement for any finite material set and any finite list of rods.
The weak identities hold for every test potential on the nodes. There
is no sign assumption on individual rod currents.
-/
namespace Diode.Bands
noncomputable section
open Patch

structure Rod (ι V : Type) where
  a : V
  b : V
  m : ι
  w : ℝ

namespace Table

variable {ι V : Type} (d : Table ι)

def form (u φ : V → ℝ) : List (Rod ι V) → ℝ
  | [] => 0
  | e :: tail => e.w*(d.K e.m (u e.b)-d.K e.m (u e.a))*(φ e.b-φ e.a)+form u φ tail

structure State (a b : V) (u v : V → ℝ) (es : List (Rod ι V)) (f r : ℝ) : Prop where
  data : u a = 0 ∧ u b = d.L ∧ v a = d.L ∧ v b = 0
  within : ∀ i, 0 ≤ u i ∧ u i ≤ d.L ∧ 0 ≤ v i ∧ v i ≤ d.L
  positive : ∀ e ∈ es, 0 < e.w
  forward : ∀ φ, d.form u φ es = f*(φ b-φ a)
  reverse : ∀ φ, d.form v φ es = r*(φ a-φ b)

def Network (f r : ℝ) :=
  0 < f ∧ 0 < r ∧ ∃ (V : Type) (a b : V) (u v : V → ℝ) (es : List (Rod ι V)),
    d.State a b u v es f r

def Optimal (R : ℝ) := 0 < R ∧ SeriesOnly d.K 0 d.L d.L 0 R 1 ∧
  ∀ f r : ℝ, SP d.K 0 d.L d.L 0 f r → 0 < f → 0 < r → ratio f r ≤ R

variable {d} {R f r : ℝ} {a b : V} {u v : V → ℝ} {es : List (Rod ι V)}

theorem State.swap (s : d.State a b u v es f r) : d.State b a v u es r f :=
  ⟨⟨s.data.2.2.2,s.data.2.2.1,s.data.2.1,s.data.1⟩,
    fun i => ⟨(s.within i).2.2.1,(s.within i).2.2.2,(s.within i).1,(s.within i).2.1⟩,
    s.positive,s.reverse,s.forward⟩

theorem State.test (s : d.State a b u v es f r)
    (F : Scalar) (G : ℝ → ℝ) (h : ∀ m, Good (d.K m) F G d.L 0 d.L) :
    f*(F d.L 0-F 0 d.L) ≤ r*(G 0-G d.L) := by
  let p := fun i => F (u i) (v i)
  let q := fun i => G (v i)
  have t : ∀ l : List (Rod ι V), (∀ e ∈ l, 0 < e.w) → d.form u p l + d.form v q l ≤ 0 := by
    intro l pos
    induction l with
    | nil => simp [form]
    | cons e l ih =>
      have o := s.within e.a
      have z := s.within e.b
      have m := h e.m o.1 o.2.1 o.2.2.1 o.2.2.2 z.1 z.2.1 z.2.2.1 z.2.2.2
      simp only [Aux.sec,pair] at m
      have step : e.w*(d.K e.m (u e.b)-d.K e.m (u e.a))*(p e.b-p e.a)+
          e.w*(d.K e.m (v e.b)-d.K e.m (v e.a))*(q e.b-q e.a) ≤ 0 := by
        dsimp only [p,q]
        linarith only [mul_nonpos_of_nonneg_of_nonpos (pos e (List.mem_cons_self ..)).le m]
      rw [form,form]
      linarith only [step,ih (fun i h => pos i (List.mem_cons_of_mem _ h))]
  have j := t es s.positive
  rw [s.forward,s.reverse] at j
  obtain ⟨e₁,e₂,e₃,e₄⟩ := s.data
  simp only [p,q,e₁,e₂,e₃,e₄] at j
  linarith only [j]

theorem Paid.cap {p : ℕ} (w : d.Paid R p d.L 0) (s : d.State a b u v es f r)
    (hf : 0 < f) (hr : 0 < r) : f ≤ p*R*r := by
  obtain ⟨F,G,good,origin,init,limit,_,_,hit⟩ := w
  have c := s.test F G good
  rw [origin,init,sub_zero,sub_zero] at c
  linarith only [mul_le_mul_of_nonneg_left (hit d.Lpos d.L le_rfl) hf.le,
    c,mul_le_mul_of_nonneg_left limit hr.le]

theorem Paid.all {p : ℕ} (w : d.Paid R p d.L 0) (net : d.Network f r) :
    ratio f r ≤ p*R := by
  obtain ⟨hf,hr,V,a,b,u,v,es,s⟩ := net
  exact ratio_le hf hr (w.cap s hf hr) (w.cap s.swap hr hf)

variable [Fintype ι] [Nonempty ι]

theorem limit (d : Table ι) :
    ∃ R : ℝ, d.Optimal R ∧ ∀ f r : ℝ, d.Network f r → ratio f r ≤ factor d.N*R := by
  obtain ⟨R,v,w⟩ := d.path
  exact ⟨R,⟨w.pos,w.series,fun _ _ h hf hr => ratio_le hf hr (w.ceiling h)
    (w.ceiling h.flip)⟩,fun _ _ h => w.paid.all h⟩

theorem even_limit (d : Table ι) (i : ℕ) (hn : d.N = 2*(i+1)) :
    ∃ R : ℝ, d.Optimal R ∧ ∀ f r : ℝ, d.Network f r → ratio f r/R ≤ 2*(i:ℝ)+1 := by
  obtain ⟨R,p,b⟩ := d.limit
  have z : factor d.N = 2*i+1 := by unfold factor;omega
  refine ⟨R,p,fun f r e => (div_le_iff₀ p.1).mpr ?_⟩
  have o := b f r e
  rw [z,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at o
  exact o

end Table
end
end Diode.Bands

