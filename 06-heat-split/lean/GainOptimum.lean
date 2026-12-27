import GainNetwork
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Gain
open HeatSplit Bridge Finset Filter
open scoped Topology

/-- Fixed positive hardware. Reverse flow order, as in HeatSplit.run. -/
structure Tube where
  H : ℝ
  V : ℝ
  K : ℝ
  hp : 0 < H
  vp : 0 < V
  kp : 0 < K

def stage (s : Tube) : Stage := ⟨s.H,2/s.K+1/s.V,1⟩
def train (l : List Tube) := l.map stage

/-- Strict hot inlet gap, cold outlet approach and hot outlet approach. -/
def feasible : List Tube → ℝ → Prop
  | [], x => 0 < x
  | s::l, x => feasible l x ∧ (run (train l) x).t < s.H ∧
    frac (stage s) x < 1 ∧ x*frac (stage s) x < s.V

theorem hardware (s : Tube) : 0 < (stage s).d := by
  have := s.kp
  have := s.vp
  dsimp [stage]; positivity

theorem physical_heating {x : ℝ} {l : List Tube} (h : feasible l x) :
    0 < x ∧ Heating (train l) x := by
  induction l with
  | nil => exact ⟨h,trivial⟩
  | cons s l ih =>
    obtain ⟨hl,ha,hb,_⟩ := h
    obtain ⟨hx,hH⟩ := ih hl
    have := hardware s
    exact ⟨hx,hH,ha,by unfold frac; positivity,hb,rfl⟩

theorem approaches {s : Tube} {x : ℝ} {l : List Tube} (h : feasible (s::l) x) :
    let T := (run (train l) x).t
    let U := (run (train (s::l)) x).t
    U < s.H ∧ T < s.H-x*(U-T)/s.V ∧
    x*(U-T) = s.K*((s.H-U)+(s.H-x*(U-T)/s.V-T))/2 := by
  obtain ⟨hl,ha,hb,hc⟩ := h
  have hx := (physical_heating hl).1
  have hd := sub_pos.mpr ha
  dsimp only
  refine ⟨?_,?_,(energy_balance hx s.vp s.kp _ _ _).mpr rfl⟩
  · change (run (train l) x).t+frac (stage s) x*(s.H-(run (train l) x).t) < s.H
    linarith only [mul_lt_mul_of_pos_right hb hd]
  · rw [lt_sub_comm,div_lt_iff₀ s.vp]
    change x*((run (train l) x).t+frac (stage s) x*(s.H-(run (train l) x).t) -
      (run (train l) x).t) < _
    linarith only [mul_lt_mul_of_pos_right hc hd]

theorem open_flow {x : ℝ} {l : List Tube} (h : feasible l x) :
    ∀ᶠ w in 𝓝 x, feasible l w := by
  induction l with
  | nil => exact lt_mem_nhds h
  | cons s l ih =>
    obtain ⟨hl,ha,hb,hc⟩ := h
    obtain ⟨hx,hH⟩ := physical_heating hl
    have hd := hardware s
    have ht := (branch_deriv (train l) hx (d_pos hx hH)).1.continuousAt
    have hr : ContinuousAt (frac (stage s)) x := by
      unfold frac
      exact continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by dsimp; positivity)
    have hh : ∀ᶠ z in 𝓝 x, z*frac (stage s) z < s.V :=
      (continuousAt_id.mul hr).eventually (gt_mem_nhds hc)
    filter_upwards [ih hl,ht.eventually (gt_mem_nhds ha),
      hr.eventually (gt_mem_nhds hb), hh] with w hw hT hR hV
    exact ⟨hw,hT,hR,hV⟩

variable {ι : Type*} [Fintype ι]
variable {b : ι → List Tube} {x y : ι → ℝ} {n c : ℝ}

def model (b : ι → List Tube) (i : ι) := train (b i)
def domain (b : ι → List Tube) (x : ι → ℝ) :=
  {y : ι → ℝ | (∑ i, y i) = ∑ i, x i ∧ ∀ i, feasible (b i) (y i)}

theorem admissible (hy : y ∈ domain b x) : Compare (model b) x y :=
  ⟨hy.1,fun i => (physical_heating (hy.2 i)).1,fun i => (physical_heating (hy.2 i)).2⟩

theorem balanced (hn : 2 ≤ n) (hx : ∀ i, feasible (b i) (x i))
    (hl : ∀ i, 0 < (b i).length) (hk : ∀ i, ((b i).length:ℝ) ≤ n)
    (hs : ∀ i, score (model b i) (x i) = c) [Nonempty ι] :
    Nominal (model b) x n c := by
  have hy : x ∈ domain b x := ⟨rfl,hx⟩
  have hg := admissible hy
  have h1 : ∀ i, 0 < (model b i).length := by simpa [model,train] using hl
  have h2 : ∀ i, ((model b i).length:ℝ) ≤ n := by simpa [model,train] using hk
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨hp,hp',_⟩ := score_comparison (hg.hot i) (h1 i) hn (h2 i)
  exact ⟨hn,(hp.trans_le hp').trans_eq (hs i),hg.pos,hg.hot,h1,h2,hs⟩

/-- Every flow-preserving perturbation gives zero first variation at an
attained maximum. Strict approaches ensure a two-sided neighborhood. -/
theorem variation (hy : IsMaxOn (total (model b)) (domain b x) y)
    (hf : y ∈ domain b x) (d : ι → ℝ) (hd : ∑ i, d i = 0) :
    ∑ i, marginal (model b i) (y i)*d i = 0 := by
  let u := fun (z : ℝ) (i : ι) => y i+z*d i
  have hu : ∀ i, HasDerivAt (fun z => u z i) (d i) 0 := by
    intro i
    simpa [u] using (((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (y i))
  have h0 : u 0 = y := by ext; simp [u]
  have he : ∀ᶠ z in 𝓝 (0:ℝ), ∀ i, feasible (b i) (u z i) := by
    apply eventually_all.mpr
    intro i
    apply (hu i).continuousAt.eventually
    change ∀ᶠ z in 𝓝 (u 0 i), feasible (b i) z
    rw [h0]
    exact open_flow (hf.2 i)
  have hm : IsLocalMax (fun z => total (model b) (u z)) 0 := by
    change ∀ᶠ z in 𝓝 (0:ℝ), total (model b) (u z) ≤ total (model b) (u 0)
    rw [h0]
    filter_upwards [he] with z hz
    apply hy
    refine ⟨?_,hz⟩
    dsimp [u]; rw [sum_add_distrib,← mul_sum,hd,mul_zero,add_zero,hf.1]
  apply hm.hasDerivAt_eq_zero
  have hg := admissible hf
  apply HasDerivAt.sum (A := fun i z => heat (model b i) (u z i))
  intro i _
  have h := heat_deriv (hg.pos i) (hg.hot i)
  have h' : HasDerivAt (heat (model b i)) (marginal (model b i) (y i)) (u 0 i) := by
    rw [h0]; exact h
  exact h'.comp 0 (hu i)

theorem attained_order (hy : IsMaxOn (total (model b)) (domain b x) y)
    (hf : y ∈ domain b x) : Ordered (model b) x y := by
  classical
  intro i j _ _
  let d := fun k => (if k = j then (1:ℝ) else 0) - (if k = i then 1 else 0)
  have hd : ∑ k, d k = 0 := by simp [d,sum_sub_distrib]
  have hv := variation hy hf d hd
  simp [d,mul_sub,sum_sub_distrib] at hv
  linarith only [hv]

/-- Both finite-n bounds on a maximum attained in the strict hardware domain. -/
theorem attained_gain [Nonempty ι] (h : Nominal (model b) x n c)
    (hy : IsMaxOn (total (model b)) (domain b x) y) (hf : y ∈ domain b x) :
    (total (model b) y-total (model b) x)/total (model b) x ≤
      min (anyBound n) (innerBound n) :=
  le_min (finite_gain h (admissible hf))
    (finite_inner h (admissible hf) (attained_order hy hf))

end Gain
