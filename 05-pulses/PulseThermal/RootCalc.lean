import PulseThermal.RootIntervals
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! Validated difference enclosures for nine real variables. Each term
carries a value at zero, an enclosure on a closed ball and nine intervals
for coefficients in a two-point finite-difference identity. -/

noncomputable section
open Set
open scoped BigOperators
namespace PulseThermal.Root

abbrev Ix := Fin 9
abbrev V := Ix → ℝ
def rad : ℤ := 3*10^40
def radius := q rad
def cube : Set V := Metric.closedBall 0 radius
theorem radpos : 0 < radius := by
  unfold radius
  rw [← q0,strict]
  norm_num [rad]
theorem origin : (0:V) ∈ cube := Metric.mem_closedBall_self radpos.le
theorem coord {x : V} (h : x ∈ cube) (j : Ix) : |x j| ≤ radius := by
  have he : dist (x j) ((0:V) j) ≤ radius := (dist_le_pi_dist x 0 j).trans h
  simpa only [Pi.zero_apply,Real.dist_eq,sub_zero] using he

structure Cell where
  zero : Interval
  full : Interval
  slope : Ix → Interval
  good : Bool

structure Model (t : Cell) (f : V → ℝ) : Prop where
  atZero : t.zero.holds (f 0)
  values : ∀ x ∈ cube, t.full.holds (f x)
  diff : ∀ x ∈ cube, ∀ y ∈ cube, ∃ a : V,
    (∀ j, (t.slope j).holds (a j)) ∧ f x - f y = ∑ j, a j*(x j-y j)

structure Form where
  run : V → ℝ
  box : Cell
  valid : box.good = true → Model box run

theorem neg_slope {I : Interval} {x y : ℝ} (hx : I.holds x) (hy : I.holds y)
    (hi : 0 ≤ I.lo) :
    ∃ s, I.decay.neg.holds s ∧ Real.exp (-x)-Real.exp (-y) = s*(x-y) := by
  have ord {a b : ℝ} (ha : I.holds a) (hb : I.holds b) (hab : a < b) :
      ∃ s, I.decay.neg.holds s ∧ Real.exp (-b)-Real.exp (-a) = s*(b-a) := by
    have hd (t : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    obtain ⟨t,ht,he⟩ := mvt (f := fun z => Real.exp (-z)) (g := fun z => -Real.exp (-z))
      hab (fun v _ => (hd v).continuousAt.continuousWithinAt) (fun v _ => hd v)
    have ht' := Interval.between ha hb (Ioo_subset_Icc_self ht)
    exact ⟨_,Interval.negative (Interval.exp_neg ht' hi),he⟩
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨s,hs,he⟩ := ord hx hy h
    exact ⟨s,hs,by linarith only [he]⟩
  · subst y
    exact ⟨_,Interval.negative (Interval.exp_neg hx hi),by ring⟩
  · exact ord hy hx h

namespace Form

def fixed (a : ℤ) : Form where
  run _ := q a
  box := ⟨.point a,.point a,fun _ => .point 0,true⟩
  valid _ := by
    refine ⟨Interval.mem_point _,fun _ _ => Interval.mem_point _,?_⟩
    intro x hx y hy
    exact ⟨0,fun _ => Interval.zero,by simp⟩

def axis (i : Ix) : Form where
  run w := w i
  box := ⟨.point 0,⟨-rad,rad⟩,fun j => if j=i then .point W else .point 0,true⟩
  valid _ := by
    refine ⟨Interval.zero,?_,?_⟩
    · intro x hx
      have h := abs_le.mp (coord hx i)
      exact ⟨(qneg _).trans_le h.1,h.2⟩
    · intro x hx y hy
      refine ⟨fun j => if j=i then 1 else 0,?_,?_⟩
      · intro j
        dsimp
        split
        · exact Interval.one
        · exact Interval.zero
      · simp

def neg (f : Form) : Form where
  run x := -f.run x
  box := ⟨f.box.zero.neg,f.box.full.neg,fun j => (f.box.slope j).neg,f.box.good⟩
  valid h := by
    have H := f.valid h
    refine ⟨Interval.negative H.atZero,fun x hx => Interval.negative (H.values x hx),?_⟩
    intro x hx y hy
    obtain ⟨a,ha,he⟩ := H.diff x hx y hy
    refine ⟨fun j => -a j,fun j => Interval.negative (ha j),?_⟩
    simp only [neg_mul,Finset.sum_neg_distrib,← he]
    ring

def add (f g : Form) : Form where
  run x := f.run x + g.run x
  box := ⟨f.box.zero.add g.box.zero,f.box.full.add g.box.full,
    fun j => (f.box.slope j).add (g.box.slope j),f.box.good && g.box.good⟩
  valid h := by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    have F := f.valid h1
    have G := g.valid h2
    refine ⟨Interval.plus F.atZero G.atZero,
      fun x hx => Interval.plus (F.values x hx) (G.values x hx),?_⟩
    intro x hx y hy
    obtain ⟨a,ha,he⟩ := F.diff x hx y hy
    obtain ⟨b,hb,he'⟩ := G.diff x hx y hy
    refine ⟨fun j => a j+b j,fun j => Interval.plus (ha j) (hb j),?_⟩
    simp only [add_mul,Finset.sum_add_distrib,← he,← he']
    ring

def mul (f g : Form) : Form where
  run x := f.run x * g.run x
  box := ⟨f.box.zero.mul g.box.zero,f.box.full.mul g.box.full,
    fun j => ((f.box.slope j).mul g.box.full).add ((g.box.slope j).mul f.box.full),
    f.box.good && g.box.good⟩
  valid h := by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    have F := f.valid h1
    have G := g.valid h2
    refine ⟨Interval.times F.atZero G.atZero,
      fun x hx => Interval.times (F.values x hx) (G.values x hx),?_⟩
    intro x hx y hy
    obtain ⟨a,ha,he⟩ := F.diff x hx y hy
    obtain ⟨b,hb,he'⟩ := G.diff x hx y hy
    refine ⟨fun j => a j*g.run y+b j*f.run x,fun j =>
      Interval.plus (Interval.times (ha j) (G.values y hy)) (Interval.times (hb j) (F.values x hx)),?_⟩
    simp only [add_mul,Finset.sum_add_distrib]
    simp_rw [mul_right_comm _ (g.run y) (_ - _),mul_right_comm _ (f.run x) (_ - _)]
    rw [← Finset.sum_mul,← Finset.sum_mul,← he,← he']
    ring

def decay (f : Form) : Form where
  run x := Real.exp (-f.run x)
  box := ⟨f.box.zero.decay,f.box.full.decay,
    fun j => f.box.full.decay.neg.mul (f.box.slope j),
    f.box.good && decide (0 ≤ f.box.zero.lo ∧ 0 ≤ f.box.full.lo)⟩
  valid h := by
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h3,h4⟩ := of_decide_eq_true h2
    have F := f.valid h1
    refine ⟨Interval.exp_neg F.atZero h3,fun x hx => Interval.exp_neg (F.values x hx) h4,?_⟩
    intro x hx y hy
    obtain ⟨a,ha,he⟩ := F.diff x hx y hy
    obtain ⟨s,hs,hs'⟩ := neg_slope (F.values x hx) (F.values y hy) h4
    refine ⟨fun j => s*a j,fun j => Interval.times hs (ha j),?_⟩
    simp only [mul_assoc,← Finset.mul_sum,← he]
    exact hs'

instance : Neg Form := ⟨neg⟩
instance : Add Form := ⟨add⟩
instance : Sub Form := ⟨fun a b => a.add b.neg⟩
instance : Mul Form := ⟨mul⟩

@[simp] theorem run_neg (f : Form) (x : V) : (-f).run x = -f.run x := rfl
@[simp] theorem run_add (f g : Form) (x : V) : (f+g).run x = f.run x+g.run x := rfl
@[simp] theorem run_sub (f g : Form) (x : V) : (f-g).run x = f.run x-g.run x := rfl
@[simp] theorem run_mul (f g : Form) (x : V) : (f*g).run x = f.run x*g.run x := rfl
@[simp] theorem run_decay (f : Form) (x : V) : f.decay.run x = Real.exp (-f.run x) := rfl
@[simp] theorem run_fixed (a : ℤ) (x : V) : (fixed a).run x = q a := rfl
@[simp] theorem run_axis (i : Ix) (x : V) : (axis i).run x = x i := rfl

end Form
end PulseThermal.Root
