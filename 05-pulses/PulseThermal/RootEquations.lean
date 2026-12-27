import PulseThermal.FreeLimit
import PulseThermal.RootFixed

/-! Clear the two logistic denominators before applying the fixed point
test. The nine equations encode five prescribed values and four stationary
points. Each row can be verified on its own. -/

noncomputable section
open Set
namespace PulseThermal.Root
open Free Form

def half : Form := fixed (W/2)
def one : Form := fixed W

@[simp] theorem one_run (x : V) : one.run x = 1 := qW
@[simp] theorem half_run (x : V) : half.run x = 1/2 := by
  rw [half,run_fixed]
  norm_num [q,W,Grid.S]

def valueEq (A B C p E z : Form) :=
  one + ((B+C*z)*(p*z).decay-A-E)*(one+(half*z).decay)

def slopeEq (B C p z : Form) :=
  let y := (half*z).decay
  let u := one+y
  half*y+(C-p*(B+C*z))*(p*z).decay*u*u

theorem valueEq_zero (A B C p E z : Form) (x : V) (h : (valueEq A B C p E z).run x = 0) :
    Free.residual (A.run x) (B.run x) (C.run x) (p.run x) (z.run x) = E.run x := by
  simp only [valueEq,one_run,half_run,run_add,run_mul,run_decay,run_sub,
    show -(1/2 * z.run x) = -(z.run x)/2 by ring] at h
  unfold Free.residual dataKernel limitPlane
  have hv := Real.exp_pos (-(z.run x)/2)
  field_simp
  linarith only [h]

theorem slopeEq_zero (B C p z : Form) (x : V) (h : (slopeEq B C p z).run x = 0) :
    scaled (B.run x) (C.run x) (p.run x) (z.run x) = 0 := by
  simp only [slopeEq,one_run,half_run,run_add,run_mul,run_decay,run_sub,
    show -(1/2 * z.run x) = -(z.run x)/2 by ring,Real.exp_neg] at h
  have hy := Real.exp_pos (-(z.run x)/2)
  have hp := Real.exp_pos (p.run x*z.run x)
  unfold scaled weighted velocity dataKernel
  field_simp at h ⊢
  linarith only [h]

def system (a : Ix → Form) (i : Ix) : Form :=
  match i.val with
  | 0 => half-a 0+a 1+a 4
  | 1 => valueEq (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
  | 2 => valueEq (a 0) (a 1) (a 2) (a 3) (-(a 4)) (a 6)
  | 3 => valueEq (a 0) (a 1) (a 2) (a 3) (a 4) (a 7)
  | 4 => valueEq (a 0) (a 1) (a 2) (a 3) (-(a 4)) (a 8)
  | 5 => slopeEq (a 1) (a 2) (a 3) (a 5)
  | 6 => slopeEq (a 1) (a 2) (a 3) (a 6)
  | 7 => slopeEq (a 1) (a 2) (a 3) (a 7)
  | _ => slopeEq (a 1) (a 2) (a 3) (a 8)

def ordered (y : V) : Prop :=
  0 < y 3 ∧ 0 < y 2 ∧ y 4 ≤ 0.0013 ∧ 0 < y 5 ∧ y 5 < y 6 ∧
  y 6 < y 7 ∧ y 7 < y 8 ∧ |1-y 0| < y 4

def solved (y : V) : Prop := Ripple (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (y 8)

theorem solution (a : Ix → Form)
    (h : ∀ i : Ix, contract (axis i-system a i).box)
    (ho : ∀ x ∈ cube, ordered (runAll a x)) :
    ∃ x ∈ cube, solved (runAll a x) := by
  obtain ⟨x,hx,he⟩ := solve (system a) h
  obtain ⟨hp,hc,hE,hl,hlt,htr,hrs,ht⟩ := ho x hx
  refine ⟨x,hx,hp,hc,hE,hl,hlt,htr,hrs,ht,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h0 : (half-a 0+a 1+a 4).run x = 0 := he 0
    simp only [run_add,run_sub,half_run] at h0
    simp only [runAll,Free.residual,dataKernel,limitPlane,mul_zero,neg_zero,zero_div,
      Real.exp_zero,add_zero,mul_one]
    linarith only [h0]
  · exact valueEq_zero _ _ _ _ (a 4) _ x (he 1)
  · exact valueEq_zero _ _ _ _ (-(a 4)) _ x (he 2)
  · exact valueEq_zero _ _ _ _ (a 4) _ x (he 3)
  · exact valueEq_zero _ _ _ _ (-(a 4)) _ x (he 4)
  · exact slopeEq_zero _ _ _ _ x (he 5)
  · exact slopeEq_zero _ _ _ _ x (he 6)
  · exact slopeEq_zero _ _ _ _ x (he 7)
  · exact slopeEq_zero _ _ _ _ x (he 8)

def encloses (f : Form) (lo hi : ℤ) : Prop :=
  f.box.good = true ∧ lo ≤ f.box.full.lo ∧ f.box.full.hi ≤ hi

instance (f : Form) (lo hi : ℤ) : Decidable (encloses f lo hi) := by
  unfold encloses
  infer_instance

theorem locate {f : Form} {lo hi : ℤ} (h : encloses f lo hi) {x : V} (hx : x ∈ cube) :
    f.run x ∈ Icc (q lo) (q hi) := by
  have ht := (f.valid h.1).values x hx
  exact ⟨(mono.mpr h.2.1).trans ht.1,ht.2.trans (mono.mpr h.2.2)⟩

end PulseThermal.Root
