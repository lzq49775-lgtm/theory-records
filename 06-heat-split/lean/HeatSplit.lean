import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A counterexample to Jäschke & Skogestad (2014), Appendix A.4

w = cold heat-capacity rate, v = hot heat-capacity rate, k = UA.
H and t are shifted by the common feed temperature. The model has
fixed conductance and hot-stream data. A list is in REVERSE flow order:
the head operates on the outlet of its tail. All scalars are real.
-/
noncomputable section
namespace HeatSplit

/-- The two heat balances eliminate the hot outlet as H - w*(u-t)/v.
The arithmetic-mean law then has exactly one cold outlet u. -/
theorem energy_balance {w v k : ℝ} (hw : 0 < w) (hv : 0 < v) (hk : 0 < k)
    (H t u : ℝ) :
    w*(u-t) = k*((H-u)+(H-w*(u-t)/v-t))/2 ↔
    u = t + 2/(1+(2/k+1/v)*w)*(H-t) := by
  have hn : 0 < 1+(2/k+1/v)*w := by positivity
  rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hn.ne']
  field_simp
  constructor <;> intro h <;> linarith only [h]

structure Stage where
  H : ℝ
  d : ℝ  -- 2/k + 1/v
  price : ℝ

def frac (s : Stage) (w : ℝ) := 2 / (1 + s.d * w)

/-- The local temperature factor can be recovered without knowing d. -/
theorem measured (s : Stage) (w t : ℝ) (h : s.H ≠ t) :
    ((t + frac s w * (s.H - t)) - t) / (s.H - t) = frac s w := by
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)]

structure State where
  t : ℝ       -- shifted cold outlet
  V : ℝ       -- weighted duty (minus the cost in equation 14)
  S : ℝ       -- corrected cumulative unweighted score
  C : ℝ       -- corrected weighted score
  a : ℝ       -- last increment in equation 18
  P : ℝ       -- published weighted score

def step (s : Stage) (w : ℝ) (x : State) : State :=
  let r := frac s w
  let y := x.t + r*(s.H-x.t)
  let b := r*(y+x.t-x.S)
  let a := r*(y+x.t-x.a)
  ⟨y, x.V + s.price*(w*(r*(s.H-x.t))), x.S+b, x.C+s.price*b, a, x.P+s.price*a⟩

def run : List Stage → ℝ → State
  | [], _ => ⟨0,0,0,0,0,0⟩
  | s :: l, w => step s w (run l w)

/-- A single new stage. This calculation uses the derivative of the
upstream temperature, not just the derivative of the previous duty. -/
theorem stage_deriv {w : ℝ} (hw : 0 < w) (s : Stage) (hd : 0 < s.d)
    (x : ℝ → State)
    (ht : HasDerivAt (fun u => (x u).t) (((x w).S/2-(x w).t)/w) w)
    (hv : HasDerivAt (fun u => (x u).V) ((x w).C/2) w) :
    HasDerivAt (fun u => (step s u (x u)).t)
      (((step s w (x w)).S/2-(step s w (x w)).t)/w) w ∧
    HasDerivAt (fun u => (step s u (x u)).V) ((step s w (x w)).C/2) w := by
  have hn : 0 < 1 + s.d*w := by positivity
  have hi : HasDerivAt (fun u : ℝ => u) 1 w := hasDerivAt_id' w
  have hr : HasDerivAt (frac s) ((0*(1+s.d*w)-2*(s.d*1))/(1+s.d*w)^2) w :=
    (hasDerivAt_const w (2 : ℝ)).div ((hi.const_mul s.d).const_add 1) hn.ne'
  have hj := hr.mul (HasDerivAt.const_sub s.H ht)
  constructor
  · convert ht.add hj using 1
    dsimp [step,frac]
    field_simp
    ring
  · convert hv.add ((hi.mul hj).const_mul s.price) using 1
    dsimp [step,frac]
    field_simp
    ring

/-- Corrected marginal for any number of stages and arbitrary prices.
The second conjunct is the derivative of the actual weighted duty. -/
theorem branch_deriv (l : List Stage) {w : ℝ} (hw : 0 < w)
    (hd : ∀ s ∈ l, 0 < s.d) :
    HasDerivAt (fun u => (run l u).t) (((run l w).S/2-(run l w).t)/w) w ∧
    HasDerivAt (fun u => (run l u).V) ((run l w).C/2) w := by
  induction l with
  | nil =>
    simp only [run, zero_div, sub_zero]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | cons s l ih =>
    obtain ⟨hs,hl⟩ := List.forall_mem_cons.mp hd
    exact stage_deriv hw s hs (run l) (ih hl).1 (ih hl).2

def cost (l₁ l₂ : List Stage) (W w : ℝ) :=
  -((run l₁ w).V + (run l₂ (W-w)).V)

/-- With fixed total capacity W the cost derivative is minus half
the difference of the corrected scores. -/
theorem constrained_deriv (l₁ l₂ : List Stage) {W w : ℝ}
    (hw : 0 < w) (hw' : w < W)
    (h₁ : ∀ s ∈ l₁, 0 < s.d) (h₂ : ∀ s ∈ l₂, 0 < s.d) :
    HasDerivAt (cost l₁ l₂ W) (((run l₂ (W-w)).C - (run l₁ w).C)/2) w := by
  have h := (branch_deriv l₁ hw h₁).2
  have g := (branch_deriv l₂ (sub_pos.mpr hw') h₂).2
  have i := HasDerivAt.const_sub W (hasDerivAt_id' w)
  convert (h.add (g.comp w i)).neg using 1
  ring

/-- Every stage here has v = k = 1, so d = 3. -/
def unitStage (H : ℝ) : Stage := ⟨H,3,1⟩
def left : List Stage := List.replicate 4 (unitStage 16)
def right : List Stage := [unitStage 124]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- At the balanced split both published scores are 31, but the corrected
scores are 24 and 31. The cost increases with the left allocation. -/
theorem counterexample :
    left.length = 4 ∧ right.length = 1 ∧
    (run left 1).P = 31 ∧ (run right 1).P = 31 ∧
    (run left 1).C = 24 ∧ (run right 1).C = 31 ∧
    HasDerivAt (cost left right 2) (7/2) 1 := by
  have h := constrained_deriv left right (W:=2) (w:=1) (by norm_num) (by norm_num)
    (by simp [left,unitStage]) (by simp [right,unitStage])
  norm_num [left,right,List.replicate_succ,run,step,frac,unitStage] at h ⊢
  exact h

/-- A direct feasible improvement. No derivative or optimization
algorithm is needed to refute optimality. -/
theorem improvement :
    0 < (9:ℝ)/10 ∧ (9:ℝ)/10 < 2 ∧
    cost left right 2 (9/10) < cost left right 2 1 := by
  norm_num [cost,left,right,List.replicate_succ,run,step,frac,unitStage]

/-- Rising hot inlets H_i = i+1. At w=1 every cold rise and every
terminal approach equals one. Feed is zero in the shifted coordinates. -/
def ramp : ℕ → List Stage
  | 0 => []
  | n+1 => unitStage (n+2) :: ramp n

theorem ramp_bounds (n : ℕ) :
    (run (ramp n) 1).t = n ∧
    0 ≤ (run (ramp n) 1).a ∧ (run (ramp n) 1).a ≤ n ∧
    (run (ramp n) 1).C = (run (ramp n) 1).S ∧
    (n:ℝ) ≤ 2 * (run (ramp n) 1).S ∧ (run (ramp n) 1).S ≤ 2*n ∧
    (n:ℝ)*(n+1)/4 ≤ (run (ramp n) 1).P := by
  induction n with
  | zero => norm_num [ramp,run]
  | succ n ih =>
    obtain ⟨ht,ha,ha',hc,hs,hs',hp⟩ := ih
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [ramp,run]
    simp only [step,frac,unitStage,ht,Nat.cast_succ]
    norm_num
    constructor
    all_goals repeat' apply And.intro
    all_goals linarith

/-- No multiplicative constant bounds the score distortion, even
for unit prices, equal conductances and balanced capacity rates. -/
theorem unbounded (K : ℝ) : ∃ n : ℕ, 4 ≤ n ∧ 0 < (run (ramp n) 1).C ∧
    K * (run (ramp n) 1).C < (run (ramp n) 1).P := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (8*K) 4)
  obtain ⟨_, _, _, hc, hs, hs', hp⟩ := ramp_bounds n
  have h₄ : (4:ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hK : 8*K < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn' : (0:ℝ) < n := by linarith
  have hS : 0 < (run (ramp n) 1).S := by linarith
  refine ⟨n, ?_, hc.symm ▸ hS, ?_⟩
  · exact_mod_cast h₄.le
  · rw [hc]
    linarith only [hp, mul_lt_mul_of_pos_right hK hS,
      mul_le_mul_of_nonneg_left hs' hn'.le, hn']

/-- Both terminal approaches are strictly positive for every unit of
a constant-inlet branch when v=k=1 and w>1/3. This includes a whole
neighborhood of the balanced split and the explicit alternative. -/
def approaches : List Stage → ℝ → Prop
  | [], _ => True
  | s :: l, w => approaches l w ∧
      (run l w).t < s.H ∧ (run (s :: l) w).t < s.H ∧
      (run l w).t < s.H - w*((run (s :: l) w).t - (run l w).t)

theorem unit_feasible (n : ℕ) {H w : ℝ} (hh : 0 < H) (hw : 1/3 < w) :
    approaches (List.replicate n (unitStage H)) w ∧
    (run (List.replicate n (unitStage H)) w).t < H := by
  induction n with
  | zero => simpa [run,approaches] using hh
  | succ n ih =>
    let x := (run (List.replicate n (unitStage H)) w).t
    have ht : x < H := ih.2
    have hn : 0 < 1 + 3*w := by linarith
    have h1 : 2 / (1 + 3*w) < 1 := (div_lt_iff₀ hn).mpr (by linarith)
    have h2 : w*(2 / (1 + 3*w)) < 1 := by
      rw [← mul_div_assoc, div_lt_iff₀ hn]
      linarith
    have hy : x + 2 / (1 + 3*w)*(H-x) < H := by
      linarith only [mul_lt_mul_of_pos_right h1 (sub_pos.mpr ht)]
    rw [List.replicate_succ,approaches]
    refine ⟨⟨ih.1, ht, hy, ?_⟩, hy⟩
    change x < H - w * (x + 2/(1+3*w)*(H-x) - x)
    linarith only [mul_lt_mul_of_pos_right h2 (sub_pos.mpr ht)]

theorem split_feasible {x : ℝ} (h : 1/3 < x) (h' : x < 5/3) :
    approaches left x ∧ approaches right (2-x) :=
  ⟨(unit_feasible 4 (H:=16) (by norm_num) h).1,
   (unit_feasible 1 (H:=124) (w:=2-x) (by norm_num) (by linarith)).1⟩

open Filter Topology

/-- A balanced constant-inlet train, with x = 1/UA. The extension to
x = 0 is algebraic only. All witnesses in sharpness have x > 0. -/
def flat (n : ℕ) (x : ℝ) := List.replicate n (Stage.mk 1 (1+2*x) 1)
def atOne (n : ℕ) (x : ℝ) := run (flat n x) 1

theorem flat_step (n : ℕ) (x : ℝ) :
    atOne (n+1) x = step ⟨1,1+2*x,1⟩ 1 (atOne n x) := by
  simp only [atOne, flat, List.replicate_succ, run]

theorem flat_cont (n : ℕ) :
    ContinuousAt (fun x => (atOne n x).t) 0 ∧
    ContinuousAt (fun x => (atOne n x).S) 0 ∧
    ContinuousAt (fun x => (atOne n x).C) 0 ∧
    ContinuousAt (fun x => (atOne n x).a) 0 ∧
    ContinuousAt (fun x => (atOne n x).P) 0 := by
  induction n with
  | zero =>
    simp only [atOne, flat, List.replicate_zero, run]
    exact ⟨continuousAt_const, continuousAt_const, continuousAt_const,
      continuousAt_const, continuousAt_const⟩
  | succ n ih =>
    obtain ⟨ht,hs,hc,ha,hp⟩ := ih
    simp only [flat_step, step, frac]
    repeat' apply And.intro
    all_goals fun_prop (disch := norm_num)

theorem flat_limit (n : ℕ) :
    (atOne (n+1) 0).t = 1 ∧ (atOne (n+1) 0).a = 1 ∧
    (atOne (n+1) 0).P = (n:ℝ)+1 ∧
    (atOne (n+1) 0).C = (atOne (n+1) 0).S ∧ (atOne (n+2) 0).C = 2 := by
  induction n with
  | zero => norm_num [atOne, flat, List.replicate_succ, run, step, frac]
  | succ n ih =>
    obtain ⟨ht, ha, hp, hc, _⟩ := ih
    rw [flat_step (n+1+1), flat_step (n+1)]
    norm_num [step, frac, ht, ha, hp, hc]

theorem flat_feasible (n : ℕ) {x : ℝ} (hx : 0 < x) :
    approaches (flat n x) 1 ∧ (atOne n x).t < 1 := by
  induction n with
  | zero => norm_num [atOne, flat, run, approaches]
  | succ n ih =>
    have hr : 2 / (1+(1+2*x)*1) < 1 :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hy : (atOne (n+1) x).t < 1 := by
      rw [flat_step]
      dsimp [step,frac]
      linarith only [mul_lt_mul_of_pos_right hr (sub_pos.mpr ih.2)]
    refine ⟨?_,hy⟩
    rw [flat, List.replicate_succ, approaches]
    refine ⟨ih.1, ih.2, hy, ?_⟩
    change (atOne n x).t < 1 - 1 * ((atOne (n+1) x).t - (atOne n x).t)
    linarith

/-- For each fixed length n ≥ 2 and candidate bound k < n/2 there is
a finite-conductance, strictly feasible witness defeating that bound. -/
theorem sharpness {n : ℕ} (hn : 2 ≤ n) {k : ℝ} (hk : k < (n:ℝ)/2) :
    ∃ x : ℝ, 0 < x ∧ approaches (flat n x) 1 ∧
      0 < (atOne n x).C ∧ k * (atOne n x).C < (atOne n x).P := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨_, _, hc, _, hp⟩ := flat_cont (m+2)
  have h₀ := (flat_limit m).2.2.2.2
  have h₁ := (flat_limit (m+1)).2.2.1
  have hpos : 0 < (atOne (m+2) 0).C := by rw [h₀]; norm_num
  have hlt : k * (atOne (m+2) 0).C < (atOne (m+2) 0).P := by
    rw [h₀,h₁]
    push_cast at hk ⊢
    linarith
  have e : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < (atOne (m+2) x).C ∧
      k * (atOne (m+2) x).C < (atOne (m+2) x).P :=
    ((hc.eventually (lt_mem_nhds hpos)).and
      (lt_mem_nhds (sub_pos.mpr hlt) |> (hp.sub (continuousAt_const.mul hc)).eventually
        |>.mono (fun _ h => sub_pos.mp h))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,⟨hc',hp'⟩,hx⟩ := (e.and self_mem_nhdsWithin).exists
  exact ⟨x,hx,(flat_feasible _ hx).1,hc',hp'⟩

/-- Same thermal data, unequal positive prices. The last exchanger of
branch A has price 2. B has price 41/31. Lists use reverse flow order. -/
def pricedLeft : List Stage :=
  ⟨16,3,2⟩ :: List.replicate 3 (unitStage 16)
def pricedRight : List Stage := [⟨124,3,41/31⟩]

theorem economic_counterexample :
    (run pricedLeft 1).P = 41 ∧ (run pricedRight 1).P = 41 ∧
    (run pricedLeft 1).C = 29 ∧ (run pricedRight 1).C = 41 ∧
    HasDerivAt (cost pricedLeft pricedRight 2) 6 1 := by
  have h := constrained_deriv pricedLeft pricedRight (W:=2) (w:=1)
    (by norm_num) (by norm_num) (by simp [pricedLeft,unitStage]) (by simp [pricedRight])
  norm_num [pricedLeft,pricedRight,List.replicate_succ,run,step,frac,unitStage] at h ⊢
  exact h

#print axioms economic_counterexample
#print axioms flat_cont
#print axioms flat_limit
#print axioms flat_feasible
#print axioms sharpness
#print axioms unit_feasible
#print axioms split_feasible
#print axioms ramp_bounds
#print axioms unbounded
#print axioms energy_balance
#print axioms measured
#print axioms stage_deriv
#print axioms branch_deriv
#print axioms constrained_deriv
#print axioms counterexample
#print axioms improvement
end HeatSplit
