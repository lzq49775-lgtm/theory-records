import Saturation
import RodSharp

/-! For the alternating example, arbitrary wiring cannot gain in
performance or save a rod at exact optimality. -/
namespace Diode.Bands
noncomputable section
namespace Pattern
variable (s : Pattern) {x X : ℝ}

def profile (t : ℝ) (ht : 0 < t) : ℝ ≃o ℝ :=
  iso s.table.T (fun i => if i=0 then 1 else t)
    (fun i => by dsimp only;split <;> first | exact zero_lt_one | exact ht) s.table.N

theorem atOne : s.table.T 1=s.A := by
  change s.A+s.c*s.p*(0:ℕ)=s.A
  simp

theorem mass (t : ℝ) (h : 0 < t) :
    s.profile t h s.table.L-s.profile t h 0=s.A+t*(s.c*s.X) := by
  have len : s.table.L=s.L := s.length.trans s.last
  have o : s.A<s.table.L := s.AL.trans_eq len.symm
  have first : s.profile t h s.A - s.profile t h 0 = 1*(s.A-0) := by
    exact linear s.table.ordered (fun i => if i=0 then 1 else t) (i:=0)
      s.table.pos s.table.zero.le (s.Ap.le.trans_eq s.atOne.symm)
      (s.table.zero.le.trans s.Ap.le) s.atOne.ge
  have last : s.profile t h s.table.L-s.profile t h s.A=t*(s.table.L-s.A) := by
    apply Table.splitX (d:=s.table)
      (P:=fun a b => s.profile t h b-s.profile t h a=t*(b-a)) s.Ap.le o le_rfl
    · intro a b c _ _ p q;linarith only [p,q]
    intro i hi a b l u r lo up
    have g : i≠0 := by
      intro z
      rw [z,s.atOne] at up
      linarith
    have w := linear s.table.ordered (fun i => if i=0 then 1 else t) hi
      lo (u.le.trans up) (lo.trans u.le) up
    dsimp only at w
    rw [if_neg g] at w
    exact w
  have e : s.table.L=s.A+s.c*s.X := len
  linarith only [first,last,congrArg (fun z => t*z) e]

theorem bracket (m : Bool) (hx : 0 ≤ x) (o : x ≤ X) (hX : X ≤ s.table.L) :
    1*(s.table.K m X-s.table.K m x) ≤ s.profile s.amp s.ap X-s.profile s.amp s.ap x ∧
    s.profile (1/s.amp) (one_div_pos.mpr s.ap) X-
      s.profile (1/s.amp) (one_div_pos.mpr s.ap) x ≤ 1*(s.table.K m X-s.table.K m x) := by
  let U := s.profile s.amp s.ap
  let B := s.profile (1/s.amp) (one_div_pos.mpr s.ap)
  rcases o.eq_or_lt with z|z
  · rw [z];simp
  apply Table.splitX (d:=s.table) (P:=fun a b =>
    1*(s.table.K m b-s.table.K m a) ≤ U b-U a ∧ B b-B a ≤ 1*(s.table.K m b-s.table.K m a))
    hx z hX
  · intro a b c _ _ p q;constructor <;> linarith only [p.1,p.2,q.1,q.2]
  intro i hi a b _ u _ lo up
  have top : U b-U a=(if i=0 then 1 else s.amp)*(b-a) :=
    linear s.table.ordered (fun i => if i=0 then 1 else s.amp) hi
      lo (u.le.trans up) (lo.trans u.le) up
  have low : B b-B a=(if i=0 then 1 else 1/s.amp)*(b-a) :=
    linear s.table.ordered (fun i => if i=0 then 1 else 1/s.amp) hi
      lo (u.le.trans up) (lo.trans u.le) up
  rw [top,low,s.table.cell m hi lo (u.le.trans up) (lo.trans u.le) up,one_mul]
  by_cases k : i=0
  · subst i;rw [if_pos rfl,if_pos rfl];exact ⟨le_rfl,le_rfl⟩
  rw [if_neg k,if_neg k]
  exact ⟨mul_le_mul_of_nonneg_right (s.bounds m i).2 (sub_nonneg.mpr u.le),
    mul_le_mul_of_nonneg_right (s.bounds m i).1 (sub_nonneg.mpr u.le)⟩

def envelope : Envelope s.table s.R where
  U := s.profile s.amp s.ap
  B := s.profile (1/s.amp) (one_div_pos.mpr s.ap)
  c := fun _ => 1
  cp := fun _ => zero_lt_one
  pos := s.pos
  top := fun m _ _ a b c => (s.bracket m a b c).1
  base := fun m _ _ a b c => (s.bracket m a b c).2
  total := by
    rw [s.mass,s.mass]
    have e : s.R*(1/s.amp*(s.c*s.X))=s.X := by
      unfold amp
      have a := s.pos
      have b := s.cp
      field_simp;ring
    rw [mul_add,e]
    unfold A amp Pattern.X p;ring

theorem unrestricted {V : Type} {a b : V} {u v : V → ℝ} {es : List (Rod Bool V)}
    {f r : ℝ} (state : s.table.State a b u v es f r) (hf : 0 < f) (hr : 0 < r) :
    ratio f r ≤ s.R ∧ (ratio f r=s.R → 2*s.n ≤ es.length) := by
  refine ⟨s.envelope.ceiling state hf hr,?_⟩
  intro h
  obtain ⟨p,le,chain⟩ := s.envelope.compress state hf hr h
  have q : ratio s.R 1=s.R := by
    rw [ratio,max_eq_left s.ht.le,min_eq_right s.ht.le,div_one]
  exact (s.necessary chain.admitParallel s.pos zero_lt_one q).trans le

end Pattern

theorem optimal_size (n : ℕ) (hn : 0 < n) (R c : ℝ) (h : 1 < R) (t : 1 < c) :
    ∃ d : Table Bool, d.N=n+1 ∧ (∀ m j, 1/(R*c) ≤ d.k m j ∧ d.k m j ≤ R*c) ∧
      d.Optimal R ∧ Sized d.K false (2*n) 0 d.L d.L 0 R 1 ∧
      ∀ (V : Type) (a b : V) (u v : V → ℝ) (es : List (Rod Bool V)) (f r : ℝ),
        d.State a b u v es f r → 0 < f → 0 < r →
          ratio f r ≤ R ∧ (ratio f r=R → 2*n ≤ es.length) := by
  let s : Pattern := ⟨R,c,n,h,t,hn⟩
  exact ⟨s.table,rfl,s.bounds,s.optimal,s.chain,fun _ _ _ _ _ _ _ _ => s.unrestricted⟩

end
end Diode.Bands

