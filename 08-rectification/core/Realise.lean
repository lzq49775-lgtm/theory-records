import RodNetwork

/-! Relate the counted syntax to actual finite lists of rods. Nodes
which have identical pairs of temperatures can share a name. -/
namespace Diode.Bands
noncomputable section
variable {ι V : Type} {d : Table ι} {x X y Y f r : ℝ} {n : ℕ} {par : Bool}

namespace Table
def Built (d : Table ι) (n : ℕ) (f r : ℝ) :=
  0 < f ∧ 0 < r ∧ ∃ (V : Type) (a b : V) (u v : V → ℝ) (es : List (Rod ι V)),
    es.length=n ∧ d.State a b u v es f r

theorem Built.network (g : d.Built n f r) : d.Network f r := by
  obtain ⟨hf,hr,V,a,b,u,v,es,_,p⟩ := g
  exact ⟨hf,hr,V,a,b,u,v,es,p⟩

theorem addForm (d : Table ι) (u φ : V → ℝ) (l t : List (Rod ι V)) :
    d.form u φ (l++t) = d.form u φ l + d.form u φ t := by
  induction l with
  | nil => simp [form]
  | cons e l ih => rw [List.cons_append,form,form,ih,add_assoc]

def clip (d : Table ι) (a : ℝ) := max 0 (min a d.L)

theorem clipped (d : Table ι) (hx : 0 ≤ x) (o : x ≤ d.L) : d.clip x=x := by
  rw [clip,min_eq_left o,max_eq_right hx]

theorem within (d : Table ι) (x : ℝ) : 0 ≤ d.clip x ∧ d.clip x ≤ d.L :=
  ⟨le_max_left _ _,max_le d.Lpos.le (min_le_right _ _)⟩

end Table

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
      simp only [Table.form,d.clipped hx (l.le.trans hX),d.clipped (hx.trans l.le) hX,add_zero]
    · intro φ
      simp only [Table.form,d.clipped hY (t.le.trans hy),d.clipped (hY.trans t.le) hy,add_zero]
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

theorem Sized.built (s : Sized d.K par n 0 d.L d.L 0 f r) : d.Built n f r := by
  obtain ⟨es,k,h,p,q⟩ := appendReal s le_rfl le_rfl le_rfl le_rfl d.Lpos d.Lpos
  have zero := d.clipped le_rfl d.Lpos.le
  have endpt := d.clipped d.Lpos.le le_rfl
  exact ⟨(interval s.sp).mpr d.Lpos,(interval s.sp.flip).mpr d.Lpos,ℝ × ℝ,
    (0,d.L),(d.L,0),fun i => d.clip i.1,fun i => d.clip i.2,es,k,
    ⟨⟨zero,endpt,endpt,zero⟩,fun i => ⟨(d.within i.1).1,(d.within i.1).2,d.within i.2⟩,
      h,p,q⟩⟩

theorem _root_.Diode.SP.physical (s : SP d.K 0 d.L d.L 0 f r) : d.Network f r := by
  obtain ⟨p,t⟩ := s.sized
  exact t.built.network

theorem graph_size (n : ℕ) (hn : 0 < n) (R c : ℝ) (h : 1 < R) (t : 1 < c) :
    ∃ d : Table Bool, d.N=n+1 ∧ (∀ m j, 1/(R*c) ≤ d.k m j ∧ d.k m j ≤ R*c) ∧
      d.Optimal R ∧ d.Built (2*n) R 1 ∧
      ∀ (p : ℕ) (f r : ℝ), d.Built p f r →
        ratio f r ≤ R ∧ (ratio f r=R → 2*n ≤ p) := by
  obtain ⟨d,u,v,j,q,b⟩ := optimal_size n hn R c h t
  refine ⟨d,u,v,j,q.built,?_⟩
  intro p f r s
  obtain ⟨hf,hr,V,a,g,x,y,es,w,ok⟩ := s
  rw [← w];exact b _ _ _ _ _ _ _ _ ok hf hr

end
end Diode.Bands

