import PulseThermal.RootCalc
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Nine simultaneous equations by a verified contraction. Input coordinates
are preconditioned. The test checks the displacement at zero and the sup-norm
Lipschitz constant on a closed ball of radius 10^(-40). -/

noncomputable section
open Set
open scoped NNReal BigOperators
namespace PulseThermal.Root

def centerTol : ℤ := 15*10^39
def slopeTol : ℤ := 15*10^78
theorem centerTol_eq : q centerTol = radius/2 := by
  norm_num [radius,q,centerTol,rad,W,Grid.S]
theorem slopeTol_eq : q slopeTol = 1/20 := by
  norm_num [q,slopeTol,W,Grid.S]

def within (a : Interval) (d : ℤ) : Prop := -d ≤ a.lo ∧ a.hi ≤ d
instance (a : Interval) (d : ℤ) : Decidable (within a d) := by unfold within; infer_instance

def contract (t : Cell) : Prop :=
  t.good = true ∧ within t.zero centerTol ∧ ∀ j : Ix, within (t.slope j) slopeTol

instance (t : Cell) : Decidable (contract t) := by unfold contract; infer_instance

theorem start {f : Form} (hf : contract f.box) : |f.run 0| ≤ radius/2 :=
  (Interval.abs_bound (f.valid hf.1).atZero hf.2.1.1 hf.2.1.2).trans_eq centerTol_eq

theorem scalar_step {f : Form} (hf : contract f.box) (x : V) (hx : x ∈ cube)
    (y : V) (hy : y ∈ cube) :
    |f.run x - f.run y| ≤ (1/2)*dist x y := by
  obtain ⟨a,ha,he⟩ := (f.valid hf.1).diff x hx y hy
  rw [he]
  calc
    _ ≤ ∑ j, |a j*(x j-y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Ix, (1/20)*dist x y := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have h1 := (Interval.abs_bound (ha j) (hf.2.2 j).1 (hf.2.2 j).2).trans_eq slopeTol_eq
      rw [abs_mul]
      have h2 : |x j-y j| ≤ dist x y := by
        rw [← Real.dist_eq]
        exact dist_le_pi_dist _ _ _
      exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Ix]
      linarith only [dist_nonneg (x := x) (y := y)]

def runAll (F : Ix → Form) (x : V) : V := fun i => (F i).run x

theorem vector_step {F : Ix → Form} (h : ∀ i, contract (F i).box)
    (x : V) (hx : x ∈ cube) (y : V) (hy : y ∈ cube) :
    dist (runAll F x) (runAll F y) ≤ (1/2)*dist x y := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq]
  exact scalar_step (h i) x hx y hy

theorem invariant {F : Ix → Form} (h : ∀ i, contract (F i).box) :
    MapsTo (runAll F) cube cube := by
  have small : dist (runAll F 0) 0 ≤ radius/2 := by
    rw [dist_pi_le_iff (half_pos radpos).le]
    intro i
    rw [Real.dist_eq,Pi.zero_apply,sub_zero]
    exact start (h i)
  intro x hx
  have h1 := vector_step h x hx 0 origin
  change dist x 0 ≤ radius at hx
  change dist (runAll F x) 0 ≤ radius
  linarith only [small,h1,hx,dist_triangle (runAll F x) (runAll F 0) 0]

theorem fixed_point {F : Ix → Form} (h : ∀ i, contract (F i).box) :
    ∃ x ∈ cube, runAll F x = x := by
  have lip : LipschitzOnWith (1/2:ℝ≥0) (runAll F) cube := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    simpa using vector_step h
  have cont : ContinuousOn (fun x => dist (runAll F x) x) cube :=
    fun x hx => Filter.Tendsto.dist (lip.continuousOn x hx) (continuousOn_id x hx)
  have hc : IsCompact cube := isCompact_closedBall _ _
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn ⟨0,origin⟩ cont
  have hy := invariant h hx
  have h1 : dist (runAll F x) x ≤ dist (runAll F (runAll F x)) (runAll F x) := hm hy
  have h2 := vector_step h _ hy _ hx
  have hn := dist_nonneg (x := runAll F x) (y := x)
  exact ⟨x,hx,dist_eq_zero.mp (by linarith only [h1,h2,hn])⟩

/-- Precondition the variables, keeping the equations themselves unchanged. -/
theorem solve (F : Ix → Form) (h : ∀ i : Ix, contract (Form.axis i - F i).box) :
    ∃ x ∈ cube, ∀ i : Ix, (F i).run x = 0 := by
  obtain ⟨x,hx,he⟩ := fixed_point (F := fun i => Form.axis i - F i) h
  refine ⟨x,hx,fun i => ?_⟩
  have e := congrFun he i
  simp only [runAll,Form.run_sub,Form.run_axis] at e
  linarith only [e]

end PulseThermal.Root
