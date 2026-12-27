import HeatSplit
import Curvature
import Mathlib.Topology.Order.IntermediateValue

/-!
A three-stage versus one-stage test of §§4, A.3 in Jäschke & Skogestad (2014).
Reverse flow order, unit prices. Both finite v = UA = 1 and an isothermal
source at UA = 2/3 have exactly d = 3. All rates are in kW/K.
-/
noncomputable section
namespace ThreePlusOne
open HeatSplit Set
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Isothermal hot source. The hot terminal temperatures are both H. -/
theorem constant_source {w : ℝ} (hw : 0 < w) (H t y : ℝ) :
    w*(y-t) = (2/3)*((H-y)+(H-t))/2 ↔
    y = t + 2/(1+3*w)*(H-t) := by
  have hn : 0 < 1 + 3*w := by positivity
  rw [← sub_eq_iff_eq_add', div_mul_eq_mul_div (2:ℝ) (1+3*w) (H-t), eq_div_iff hn.ne']
  constructor <;> intro h <;> linarith only [h]

theorem finite_source {w : ℝ} (hw : 0 < w) (H t y : ℝ) :
    w*(y-t) = ((H-y)+(H-w*(y-t)-t))/2 ↔
    y = t + 2/(1+3*w)*(H-t) := by
  have h := energy_balance hw (v:=1) (k:=1) (by norm_num) (by norm_num) H t y
  norm_num at h
  exact h

def A : List Stage := [unitStage 24,unitStage 20,unitStage 16]
def B : List Stage := [unitStage 100]

theorem equal_scores_wrong :
    A.length = 3 ∧ B.length = 1 ∧
    (run A 1).P = 25 ∧ (run B 1).P = 25 ∧
    (run A 1).C = 23 ∧ (run B 1).C = 25 ∧
    HasDerivAt (cost A B 2) 1 1 := by
  have h := constrained_deriv A B (W:=2) (w:=1) (by norm_num) (by norm_num)
    (by simp [A,unitStage]) (by simp [B,unitStage])
  norm_num [A,B,run,step,frac,unitStage] at h ⊢
  exact h

theorem better :
    cost A B 2 1 = -69 ∧
    cost A B 2 (97/100) = -(1687353917760/24448576639) ∧
    cost A B 2 (97/100) < cost A B 2 1 := by
  norm_num [cost,A,B,run,step,frac,unitStage]

private theorem add_stage {w H : ℝ} {l : List Stage} (hw : 1/3 < w)
    (hl : approaches l w) (hi : (run l w).t < H) :
    approaches (unitStage H :: l) w ∧ (run (unitStage H :: l) w).t < H := by
  let x := (run l w).t
  have hp : 0 < H-x := sub_pos.mpr hi
  have hn : 0 < 1+3*w := by linarith
  have h1 : 2/(1+3*w) < 1 := (div_lt_iff₀ hn).mpr (by linarith)
  have h2 : w*(2/(1+3*w)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hn]
    linarith
  have hy : x + 2/(1+3*w)*(H-x) < H := by
    linarith only [mul_lt_mul_of_pos_right h1 hp]
  rw [approaches]
  refine ⟨⟨hl, hi, hy, ?_⟩, hy⟩
  change x < H - w * (x + 2/(1+3*w)*(H-x) - x)
  linarith only [mul_lt_mul_of_pos_right h2 hp]

theorem positive_approaches {x : ℝ} (lo : 1/3 < x) (hi : x < 5/3) :
    approaches A x ∧ approaches B (2-x) := by
  have h := add_stage (H:=16) (l:=[]) lo trivial (by norm_num [run])
  have k := add_stage (H:=20) lo h.1 (lt_trans h.2 (by norm_num))
  exact ⟨(add_stage (H:=24) lo k.1 (lt_trans k.2 (by norm_num))).1,
    (add_stage (H:=100) (l:=[]) (w:=2-x) (by linarith) trivial (by norm_num [run])).1⟩

/-- The missing term persists at every admissible allocation. -/
theorem bias (x : ℝ) :
    (run A x).P - (run A x).C = 16*(2/(1+3*x))^3 ∧
    (run B (2-x)).P = (run B (2-x)).C := by
  constructor
  · simp only [A,run,step,unitStage,frac]
    ring
  · rfl

theorem excludes_stationary {x : ℝ} (lo : 0 < x)
    (eq : (run A x).C = (run B (2-x)).C) :
    (run B (2-x)).P < (run A x).P := by
  have hp : 0 < 16*(2/(1+3*x))^3 := by positivity
  linarith only [(bias x).1,(bias x).2,eq,hp]

#print axioms constant_source
#print axioms finite_source
#print axioms equal_scores_wrong
#print axioms better
#print axioms positive_approaches
#print axioms bias
#print axioms excludes_stationary


def leftThermal : List (ℝ × ℝ) := [(24,3),(20,3),(16,3)]
def rightThermal : List (ℝ × ℝ) := [(100,3)]

theorem same_heat :
    Curvature.weighted (Curvature.chain leftThermal) = (fun x => (run A x).V) ∧
    Curvature.weighted (Curvature.chain rightThermal) = (fun x => (run B x).V) := by
  constructor <;> funext x <;>
    simp only [Curvature.weighted,Curvature.chain,Curvature.outlet,Curvature.amtd,
      leftThermal,rightThermal,A,B,run,step,unitStage,frac] <;> ring

private theorem physical {x : ℝ} (lo : 1/3 < x) (hi : x < 5/3) :
    Curvature.Feasible leftThermal x ∧ Curvature.Feasible rightThermal (2-x) := by
  have hr : ∀ t : ℝ, 1/3 < t → Curvature.amtd 3 t < 1 := by
    intro t ht
    exact (div_lt_iff₀ (by linarith : (0:ℝ) < 1 + 3*t)).mpr (by linarith)
  have h := (positive_approaches lo hi).1
  rw [A,approaches,approaches,approaches] at h
  refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
  · exact ⟨⟨⟨trivial, by norm_num, h.1.1.2.1, hr x lo⟩,
        by norm_num, h.1.2.1, hr x lo⟩, by norm_num, h.2.1, hr x lo⟩
  · exact ⟨trivial, by norm_num, (by norm_num [Curvature.chain]), hr _ (by linarith)⟩

/-- A quartic suffices to enclose the actual optimum. -/
def F (x : ℝ) := 324*x^4 - 4563*x^3 + 4257*x^2 - 201*x + 55

theorem numerator {x : ℝ} (lo : 1/3 < x) (hi : x < 5/3) :
    (run A x).C - (run B (2-x)).C =
      64 * F x / ((1+3*x)^4 * (1+3*(2-x))^2) := by
  have h : 0 < 1+3*x := by linarith
  have k : 0 < 1+3*(2-x) := by linarith
  simp only [A,B,run,step,unitStage,frac,F]
  field_simp
  ring

theorem bracket :
    ∃ x : ℝ, x ∈ Ioo (966611367006/10^12) (966611367007/10^12) ∧
      (run A x).C = (run B (2-x)).C := by
  let a : ℝ := 966611367006/10^12
  let b : ℝ := 966611367007/10^12
  have ha : 0 < F a := by norm_num [F,a]
  have hb : F b < 0 := by norm_num [F,b]
  have hh : Continuous F := by unfold F; fun_prop
  obtain ⟨x,hx,hf⟩ := intermediate_value_Icc' (a:=a) (b:=b)
    (by norm_num [a,b]) hh.continuousOn (show (0:ℝ) ∈ Icc (F b) (F a) from ⟨hb.le,ha.le⟩)
  have lt : a < x := hx.1.lt_of_ne (by intro he; rw [he,hf] at ha; exact (lt_irrefl _ ha))
  have gt : x < b := hx.2.lt_of_ne (by intro he; rw [← he,hf] at hb; exact (lt_irrefl _ hb))
  refine ⟨x, ⟨lt,gt⟩, sub_eq_zero.mp ?_⟩
  rw [numerator (lt_trans (by norm_num [a]) lt) (lt_trans gt (by norm_num [b])),hf]
  simp


theorem true_optimum :
    ∃ x : ℝ, x ∈ Ioo (966611367006/10^12) (966611367007/10^12) ∧
      approaches A x ∧ approaches B (2-x) ∧
      (run A x).C = (run B (2-x)).C ∧ (run B (2-x)).P < (run A x).P ∧
      ∀ y : ℝ, y ∈ Ioo (1/3) (5/3) → y ≠ x → cost A B 2 x < cost A B 2 y := by
  obtain ⟨x,hx,he⟩ := bracket
  have lo : 1/3 < x := lt_trans (by norm_num) hx.1
  have hi : x < 5/3 := lt_trans hx.2 (by norm_num)
  have hp := positive_approaches lo hi
  refine ⟨x,hx,hp.1,hp.2,he,excludes_stationary (by linarith) he,?_⟩
  intro y hy hne
  have hx' : x ∈ Icc (min x y) (max x y) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hy' : y ∈ Icc (min x y) (max x y) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hf : ∀ z ∈ Icc (min x y) (max x y),
      Curvature.Feasible leftThermal z ∧ Curvature.Feasible rightThermal (2-z) :=
    fun z hz => physical (lt_of_lt_of_le (lt_min lo hy.1) hz.1)
       (lt_of_le_of_lt hz.2 (max_lt hi hy.2))
  have hd : deriv (Curvature.weighted (Curvature.chain leftThermal)) x =
      deriv (Curvature.weighted (Curvature.chain rightThermal)) (2-x) := by
    rw [same_heat.1,same_heat.2,
      (branch_deriv A (w:=x) (by linarith) (by simp [A,unitStage])).2.deriv,
      (branch_deriv B (w:=2-x) (by linarith) (by simp [B,unitStage])).2.deriv,he]
  have h := Curvature.unique_split leftThermal rightThermal (by simp [leftThermal])
      (by simp [rightThermal]) hf hx' hd y hy' hne
  rw [same_heat.1,same_heat.2] at h
  exact neg_lt_neg h

#print axioms same_heat
#print axioms numerator
#print axioms bracket
#print axioms true_optimum

/-- Marginal differences, on the same scale. Positive publishedGap recommends
    increasing the flow to A. A positive cost derivative opposes that move. -/
def publishedGap (x : ℝ) := (run A x).P - (run B (2-x)).P
def trueGap (x : ℝ) := (run A x).C - (run B (2-x)).C

private theorem slope_anti (l : List (ℝ × ℝ)) (hn : l ≠ [])
    (h : ∀ w ∈ Ioo (1/3 : ℝ) (5/3), Curvature.Feasible l w) :
    StrictAntiOn (deriv (Curvature.weighted (Curvature.chain l)))
      (Ioo (1/3 : ℝ) (5/3)) := by
  have neg : ∀ w ∈ Ioo (1/3 : ℝ) (5/3),
      deriv (deriv (Curvature.weighted (Curvature.chain l))) w < 0 :=
    fun w hw => (Curvature.chain_curvature l (h w hw).1 (h w hw).2 hn).2.2
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro w hw
    exact (differentiableAt_of_deriv_ne_zero (neg w hw).ne).continuousAt.continuousWithinAt
  · exact fun w hw => neg w (interior_subset hw)

theorem gaps_decrease :
    StrictAntiOn trueGap (Ioo (1/3 : ℝ) (5/3)) ∧
    StrictAntiOn publishedGap (Ioo (1/3 : ℝ) (5/3)) := by
  have left := slope_anti leftThermal (by simp [leftThermal])
    (fun _ hw => (physical hw.1 hw.2).1)
  have right := slope_anti rightThermal (by simp [rightThermal]) (by
    intro w hw
    have a := hw.1
    have b := hw.2
    have k := (physical (x:=2-w) (by linarith) (by linarith)).2
    rw [sub_sub_cancel] at k
    exact k)
  have flip : ∀ w ∈ Ioo (1/3 : ℝ) (5/3), 2-w ∈ Ioo (1/3 : ℝ) (5/3) := by
    intro w hw
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have base : StrictAntiOn trueGap (Ioo (1/3 : ℝ) (5/3)) := by
    intro x hx y hy hxy
    have h1 := left hx hy hxy
    have h2 := right (flip y hy) (flip x hx) (by linarith)
    rw [same_heat.1,
        (branch_deriv A (w:=x) (by linarith [hx.1]) (by simp [A,unitStage])).2.deriv,
        (branch_deriv A (w:=y) (by linarith [hy.1]) (by simp [A,unitStage])).2.deriv] at h1
    rw [same_heat.2,
        (branch_deriv B (w:=2-x) (by linarith [hx.2]) (by simp [B,unitStage])).2.deriv,
        (branch_deriv B (w:=2-y) (by linarith [hy.2]) (by simp [B,unitStage])).2.deriv] at h2
    unfold trueGap
    linarith only [h1,h2]
  refine ⟨base,?_⟩
  intro x hx y hy hxy
  have ht := base hx hy hxy
  have hp : 0 < 1 + 3*x := by linarith [hx.1]
  have hd : 2/(1+3*y) < 2/(1+3*x) :=
    div_lt_div_of_pos_left (by norm_num) hp (by linarith)
  have hy' : 0 < 1 + 3*y := by linarith
  have hc := pow_lt_pow_left₀ hd (by positivity) (show (3:ℕ) ≠ 0 by decide)
  unfold trueGap at ht
  unfold publishedGap
  linarith only [ht,hc,(bias x).1,(bias x).2,(bias y).1,(bias y).2]

theorem cost_slope {x : ℝ} (hx : x ∈ Ioo (1/3 : ℝ) (5/3)) :
    deriv (cost A B 2) x = -trueGap x / 2 := by
  have h := constrained_deriv A B (W:=2) (w:=x) (by linarith [hx.1]) (by linarith [hx.2])
    (by simp [A,unitStage]) (by simp [B,unitStage])
  rw [h.deriv]
  unfold trueGap
  ring

/-- The *entire* strict sign-reversal locus, with the optimum as left endpoint. -/
theorem reversal_interval :
    ∃ a : ℝ, a ∈ Ioo (966611367006/10^12) (966611367007/10^12) ∧
      (∀ y : ℝ, y ∈ Ioo (1/3) (5/3) → y ≠ a → cost A B 2 a < cost A B 2 y) ∧
      ∀ x : ℝ, x ∈ Ioo (1/3) (5/3) →
        (0 < publishedGap x * deriv (cost A B 2) x ↔ x ∈ Ioo a 1) := by
  obtain ⟨a,ha,_,_,he,_,hm⟩ := true_optimum
  have ha' : a ∈ Ioo (1/3 : ℝ) (5/3) :=
    ⟨lt_trans (by norm_num) ha.1,lt_trans ha.2 (by norm_num)⟩
  have ha1 : a < 1 := lt_trans ha.2 (by norm_num)
  have z : trueGap a = 0 := sub_eq_zero.mpr he
  have q : publishedGap 1 = 0 := by norm_num [publishedGap,A,B,run,step,frac,unitStage]
  have h1 : (1:ℝ) ∈ Ioo (1/3) (5/3) := by norm_num
  refine ⟨a,ha,hm,?_⟩
  intro x hx
  have a1 := gaps_decrease.1.lt_iff_lt hx ha'
  have a2 := gaps_decrease.1.lt_iff_lt ha' hx
  have p1 := gaps_decrease.2.lt_iff_lt hx h1
  have p2 := gaps_decrease.2.lt_iff_lt h1 hx
  rw [z] at a1 a2
  rw [q] at p1 p2
  rw [cost_slope hx,mul_pos_iff]
  constructor
  · rintro (⟨hp,hc⟩ | ⟨hp,hc⟩)
    · exact ⟨a1.mp (by linarith only [hc]),p2.mp hp⟩
    · have hxa := a2.mp (by linarith only [hc])
      exact False.elim ((not_lt_of_ge (le_of_lt (lt_trans hxa ha1))) (p1.mp hp))
  · intro h
    exact Or.inl ⟨p2.mpr h.2,by linarith only [a1.mpr h.1]⟩

theorem opposite_at_97 :
    1940776/10^6 < publishedGap (97/100) ∧ publishedGap (97/100) < 1940777/10^6 ∧
    100267/10^6 < deriv (cost A B 2) (97/100) ∧
    deriv (cost A B 2) (97/100) < 100268/10^6 := by
  rw [cost_slope (x:=97/100) (by norm_num)]
  norm_num [publishedGap,trueGap,A,B,run,step,frac,unitStage]

#print axioms gaps_decrease
#print axioms cost_slope
#print axioms reversal_interval
#print axioms opposite_at_97
end ThreePlusOne
