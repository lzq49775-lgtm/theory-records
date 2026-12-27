import Realise

/-! Kirchhoff networks for arbitrary increasing primitives. This includes
smooth conductivities, without approximating them by a finite table. -/
namespace Diode.Bands
noncomputable section

structure Medium (ι : Type) where
  K : ι → ℝ → ℝ
  L : ℝ
  Lpos : 0 < L
  strict : ∀ m, StrictMono (K m)

variable {ι V : Type} {d : Medium ι} {x X y Y f r : ℝ} {n : ℕ} {par : Bool}

namespace Medium
variable (d : Medium ι)
def form (u φ : V → ℝ) : List (Rod ι V) → ℝ
  | [] => 0
  | e :: tail => e.w*(d.K e.m (u e.b)-d.K e.m (u e.a))*(φ e.b-φ e.a)+form u φ tail

structure State (a b : V) (u v : V → ℝ) (es : List (Rod ι V)) (f r : ℝ) : Prop where
  data : u a = 0 ∧ u b = d.L ∧ v a = d.L ∧ v b = 0
  within : ∀ i, 0 ≤ u i ∧ u i ≤ d.L ∧ 0 ≤ v i ∧ v i ≤ d.L
  positive : ∀ e ∈ es, 0 < e.w
  forward : ∀ φ, d.form u φ es = f*(φ b-φ a)
  reverse : ∀ φ, d.form v φ es = r*(φ a-φ b)


def Built (d : Medium ι) (n : ℕ) (f r : ℝ) :=
  0 < f ∧ 0 < r ∧ ∃ (V : Type) (a b : V) (u v : V → ℝ) (es : List (Rod ι V)),
    es.length=n ∧ d.State a b u v es f r

variable {d} {a b : V} {u v : V → ℝ} {es : List (Rod ι V)}

theorem State.swap (s : d.State a b u v es f r) : d.State b a v u es r f :=
  ⟨⟨s.data.2.2.2,s.data.2.2.1,s.data.2.1,s.data.1⟩,
    fun i => ⟨(s.within i).2.2.1,(s.within i).2.2.2,(s.within i).1,(s.within i).2.1⟩,
    s.positive,s.reverse,s.forward⟩


theorem addForm (d : Medium ι) (u φ : V → ℝ) (l t : List (Rod ι V)) :
    d.form u φ (l++t) = d.form u φ l + d.form u φ t := by
  induction l with
  | nil => simp [form]
  | cons e l ih => rw [List.cons_append,form,form,ih,add_assoc]

def clip (d : Medium ι) (a : ℝ) := max 0 (min a d.L)

theorem clipped (d : Medium ι) (hx : 0 ≤ x) (o : x ≤ d.L) : d.clip x=x := by
  rw [clip,min_eq_left o,max_eq_right hx]

theorem within (d : Medium ι) (x : ℝ) : 0 ≤ d.clip x ∧ d.clip x ≤ d.L :=
  ⟨le_max_left _ _,max_le d.Lpos.le (min_le_right _ _)⟩

end Medium

private theorem interval (s : SP d.K x X y Y f r) : 0 < f ↔ x < X := by
  rcases s.sign d.strict with ⟨o,h⟩|⟨o,h⟩|⟨o,h⟩ <;> constructor <;> intro <;> linarith

private theorem appendReal (s : Sized d.K par n x X y Y f r)
    (hx : 0 ≤ x) (hX : X ≤ d.L) (hy : y ≤ d.L) (hY : 0 ≤ Y)
    (l : x < X) (t : Y < y) :
    ∃ es : List (Rod ι (ℝ × ℝ)), es.length=n ∧ (∀ e ∈ es, 0 < e.w) ∧
      (∀ φ, d.form (fun i => d.clip i.1) φ es=f*(φ (X,Y)-φ (x,y))) ∧
      (∀ φ, d.form (fun i => d.clip i.2) φ es=r*(φ (x,y)-φ (X,Y))) := by
  induction s with
  | rod m w hw a b c e =>
    refine ⟨[⟨(a,c),(b,e),m,w⟩],rfl,?_,?_,?_⟩
    · simp [hw]
    · intro φ
      simp only [Medium.form,d.clipped hx (l.le.trans hX),d.clipped (hx.trans l.le) hX,add_zero]
    · intro φ
      simp only [Medium.form,d.clipped hY (t.le.trans hy),d.clipped (hY.trans t.le) hy,add_zero]
      ring
  | @join i j a z b c u e F Q left right ih jh =>
    have p := (interval (SP.series left.sp right.sp)).mpr l
    have q := (interval (SP.series left.sp right.sp).flip).mpr t
    have az := (interval left.sp).mp p
    have zb := (interval right.sp).mp p
    have uc := (interval left.sp.flip).mp q
    have eu := (interval right.sp.flip).mp q
    obtain ⟨l1,a1,h1,f1,r1⟩ := ih hx (zb.le.trans hX) hy (hY.trans eu.le) az uc
    obtain ⟨l2,a2,h2,f2,r2⟩ := jh (hx.trans az.le) hX (uc.le.trans hy) hY zb eu
    refine ⟨l1++l2,by rw [List.length_append,a1,a2],?_,?_,?_⟩
    · intro k g
      exact (List.mem_append.mp g).elim (h1 k) (h2 k)
    · intro φ;rw [d.addForm,f1,f2];ring
    · intro φ;rw [d.addForm,r1,r2];ring
  | parallel _ _ _ ih jh =>
    obtain ⟨l1,a1,h1,f1,r1⟩ := ih hx hX hy hY l t
    obtain ⟨l2,a2,h2,f2,r2⟩ := jh hx hX hy hY l t
    refine ⟨l1++l2,by rw [List.length_append,a1,a2],?_,?_,?_⟩
    · intro k g
      exact (List.mem_append.mp g).elim (h1 k) (h2 k)
    · intro φ;rw [d.addForm,f1,f2,add_mul]
    · intro φ;rw [d.addForm,r1,r2,add_mul]

theorem Sized.integrated (s : Sized d.K par n 0 d.L d.L 0 f r) : d.Built n f r := by
  obtain ⟨es,k,h,p,q⟩ := appendReal s le_rfl le_rfl le_rfl le_rfl d.Lpos d.Lpos
  have zero := d.clipped le_rfl d.Lpos.le
  have endpt := d.clipped d.Lpos.le le_rfl
  exact ⟨(interval s.sp).mpr d.Lpos,(interval s.sp.flip).mpr d.Lpos,ℝ × ℝ,
    (0,d.L),(d.L,0),fun i => d.clip i.1,fun i => d.clip i.2,es,k,
    ⟨⟨zero,endpt,endpt,zero⟩,fun i => ⟨(d.within i.1).1,(d.within i.1).2,d.within i.2⟩,
      h,p,q⟩⟩

def Table.medium (d : Table ι) : Medium ι := ⟨d.K,d.L,d.Lpos,d.strict⟩

theorem Table.response (d : Table ι) (u φ : V → ℝ) (es : List (Rod ι V)) :
    d.medium.form u φ es = d.form u φ es := by
  induction es with
  | nil => rfl
  | cons e l ih => rw [Table.form,Medium.form,ih];rfl

theorem Table.Built.integrated {d : Table ι} (s : d.Built n f r) :
    d.medium.Built n f r := by
  obtain ⟨hf,hr,V,a,b,u,v,es,e,w⟩ := s
  refine ⟨hf,hr,V,a,b,u,v,es,e,w.data,w.within,w.positive,?_,?_⟩
  · exact fun φ => (d.response u φ es).trans (w.forward φ)
  exact fun φ => (d.response v φ es).trans (w.reverse φ)

end
end Diode.Bands

