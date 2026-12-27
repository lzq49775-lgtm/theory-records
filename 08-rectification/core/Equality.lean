import RodCount

/-!
Equality in the scaled integral bound. This argument applies to
arbitrary positive row scalings. In an extremal graph every rod
saturates both primitive comparisons and a square.
-/
namespace Diode.Bands
noncomputable section

variable {ι V : Type} {d : Table ι} {R f r x X y Y : ℝ} {a b : V}
variable {u v : V → ℝ} {es : List (Rod ι V)}

structure Envelope (d : Table ι) (R : ℝ) where
  U : ℝ ≃o ℝ
  B : ℝ ≃o ℝ
  c : ι → ℝ
  cp : ∀ m, 0 < c m
  pos : 0 < R
  top : ∀ m ⦃x X⦄, 0 ≤ x → x ≤ X → X ≤ d.L →
    c m * (d.K m X-d.K m x) ≤ U X-U x
  base : ∀ m ⦃y Y⦄, 0 ≤ y → y ≤ Y → Y ≤ d.L →
    B Y-B y ≤ c m * (d.K m Y-d.K m y)
  total : U d.L-U 0 = R*(B d.L-B 0)

namespace Envelope
variable (e : Envelope d R)

private theorem product {K U : ℝ → ℝ} {t L : ℝ}
    (k : StrictMono K) (c : 0 < t)
    (inc : ∀ {x X}, 0 ≤ x → x ≤ X → X ≤ L → t*(K X-K x) ≤ U X-U x)
    (hx : 0 ≤ x) (hx' : x ≤ L) (hX : 0 ≤ X) (hX' : X ≤ L) :
    let P := t*(K X-K x)
    0 ≤ P*(U X-U x-P) ∧ (P*(U X-U x-P)=0 → U X-U x=P) := by
  dsimp
  rcases lt_trichotomy x X with o|o|o
  · have hp := mul_pos c (sub_pos.mpr (k o))
    exact ⟨mul_nonneg hp.le (sub_nonneg.mpr (inc hx o.le hX')),
      fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne')⟩
  · rw [o];simp
  have hp := mul_neg_of_pos_of_neg c (sub_neg.mpr (k o))
  exact ⟨mul_nonneg_of_nonpos_of_nonpos hp.le (by linarith only [inc hX o.le hx']),
    fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne)⟩

private theorem productB (m : ι) (hy : 0 ≤ y) (hy' : y ≤ d.L) (hY : 0 ≤ Y) (hY' : Y ≤ d.L) :
    let Q := e.c m*(d.K m Y-d.K m y)
    let D := e.B Y-e.B y
    0 ≤ D*(Q-D) ∧ (D*(Q-D)=0 → Q=D) := by
  dsimp
  rcases lt_trichotomy y Y with o|o|o
  · have hp := sub_pos.mpr (e.B.strictMono o)
    exact ⟨mul_nonneg hp.le (sub_nonneg.mpr (e.base m hy o.le hY')),
      fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne')⟩
  · rw [o];simp
  have hp := sub_neg.mpr (e.B.strictMono o)
  exact ⟨mul_nonneg_of_nonpos_of_nonpos hp.le (by linarith only [e.base m hY o.le hy']),
    fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne)⟩

private theorem algebra {P Q A D : ℝ}
    (hr : 0 < R) (h : 0 ≤ P*(A-P) ∧ (P*(A-P)=0 → A=P))
    (j : 0 ≤ D*(Q-D) ∧ (D*(Q-D)=0 → Q=D)) :
    let w := P*(A+2*R*D)+Q*(R^2*D)
    0 ≤ w ∧ (w=0 → A+R*D=0 ∧ P+R*Q=0) := by
  dsimp
  have s := sq_nonneg (P+R*D)
  have z := mul_nonneg (sq_nonneg R) j.1
  constructor
  · linarith only [h.1,z,s]
  intro t
  have ha := h.2 (by linarith only [t,s,z,h.1])
  have hb := j.2 ((mul_eq_zero.mp
    (by linarith only [t,s,z,h.1] : R^2*(D*(Q-D))=0)).resolve_left
      (sq_pos_of_pos hr).ne')
  have g : P+R*D=0 := sq_eq_zero_iff.mp (by linarith only [t,s,z,h.1])
  rw [ha,hb];exact ⟨g,g⟩

def pot (x y : ℝ) := e.U x+R*e.B y
def topTest (x y : ℝ) := e.U x+2*R*e.B y
def baseTest (y : ℝ) := R^2*e.B y

def exactEdge (u v : V → ℝ) (k : Rod ι V) :=
  e.pot (u k.a) (v k.a)=e.pot (u k.b) (v k.b) ∧
  d.K k.m (u k.a)+R*d.K k.m (v k.a)=d.K k.m (u k.b)+R*d.K k.m (v k.b)

private theorem edge (m : ι) (hx : 0 ≤ x) (hx' : x ≤ d.L) (hy : 0 ≤ y) (hy' : y ≤ d.L)
    (hX : 0 ≤ X) (hX' : X ≤ d.L) (hY : 0 ≤ Y) (hY' : Y ≤ d.L) :
    let w := (d.K m X-d.K m x)*(e.topTest X Y-e.topTest x y)+
      (d.K m Y-d.K m y)*(e.baseTest Y-e.baseTest y)
    0 ≤ w ∧ (w=0 → e.pot x y=e.pot X Y ∧
      d.K m x+R*d.K m y=d.K m X+R*d.K m Y) := by
  have z := algebra e.pos
    (product (d.strict m) (e.cp m) (U:=e.U) (fun a b c => e.top m a b c) hx hx' hX hX')
    (e.productB m hy hy' hY hY')
  dsimp only [topTest,baseTest,pot] at *
  constructor
  · apply nonneg_of_mul_nonneg_right _ (e.cp m)
    linarith only [z.1]
  intro h
  obtain ⟨p,q⟩ := z.2 (by linarith only [congrArg (fun z => e.c m*z) h])
  constructor
  · linarith only [p]
  apply mul_left_cancel₀ (e.cp m).ne'
  linarith only [q]

theorem sum (s : d.State a b u v es f r) :
    f ≤ R*r ∧ (f=R*r → ∀ k ∈ es, e.exactEdge u v k) := by
  let F := fun i => e.topTest (u i) (v i)
  let G := fun i => e.baseTest (v i)
  let W := fun l => d.form u F l+d.form v G l
  have p : ∀ l : List (Rod ι V), (∀ k ∈ l, 0 < k.w) →
      0 ≤ W l ∧ (W l=0 → ∀ k ∈ l, e.exactEdge u v k) := by
    intro l
    induction l with
    | nil => simp [W,Table.form]
    | cons k l ih =>
      intro hp
      have left := s.within k.a
      have right := s.within k.b
      have b := e.edge k.m left.1 left.2.1 left.2.2.1 left.2.2.2
        right.1 right.2.1 right.2.2.1 right.2.2.2
      have q := hp k (List.mem_cons_self ..)
      have prior := ih (fun j h => hp j (List.mem_cons_of_mem _ h))
      have z := mul_nonneg q.le b.1
      dsimp only [W,F,G] at *
      rw [Table.form,Table.form]
      have one := prior.1
      constructor
      · linarith only [z,one]
      intro h j hj
      rcases List.mem_cons.mp hj with t|t
      · subst j
        apply b.2
        apply mul_left_cancel₀ q.ne'
        linarith only [h,z,one]
      exact prior.2 (by linarith only [h,z,one]) _ t
  have t := p es s.positive
  have id : W es = R*(e.B d.L-e.B 0)*(R*r-f) := by
    dsimp only [W]
    rw [s.forward,s.reverse]
    obtain ⟨l,h,z,j⟩ := s.data
    dsimp only [F,G,topTest,baseTest]
    rw [l,h,z,j]
    linarith only [congrArg (fun z => f*z) e.total]
  have g := mul_pos e.pos (sub_pos.mpr (e.B.strictMono d.Lpos))
  rw [id] at t
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right t.1 g),
    fun eq => t.2 (by rw [eq,sub_self,mul_zero])⟩

include e in
theorem ceiling (s : d.State a b u v es f r) (hf : 0 < f) (hr : 0 < r) :
    ratio f r ≤ R := ratio_le hf hr (e.sum s).1 (e.sum s.swap).1

end Envelope
end
end Diode.Bands

