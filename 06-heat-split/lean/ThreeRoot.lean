import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The scalar separator is specified by algebraic equations. All
decimal enclosures are rational constants, including the bracket for q. -/
noncomputable section
namespace Three

def W (q : ℝ) := 1-(q^6+4*q^5+6*q^4+6*q^3+2*q^2)
def N (q : ℝ) := q^2*(q^4+4*q^3+6*q^2+2*q+2)
def P (q : ℝ) := 3*q^2+4*q+2
def A (q : ℝ) := N q / W q
def M (q : ℝ) := P q / (3*W q)
def B (y : ℝ) := 1-3*y^2+2*y^3
def F (q : ℝ) := 2*(6*W q+3*N q-2*P q)^3-729*(N q)^2*W q

def lo : ℝ := 0.12366702468507459866851136160730
def hi : ℝ := 0.12366702468507459866851136160731

structure Exact (q y a m : ℝ) : Prop where
  q_pos : 0 < q
  q_lt : q < 1
  W_pos : 0 < W q
  y_pos : 0 < y
  y_lt : y < 1
  a_pos : 0 < a
  m_lb : 2/3 ≤ m
  m_ub : m < 1
  donorA : a = A q
  donorM : m = M q
  recvA : a = 4*y^3
  recvM : m = B y

structure Enclosed (q y a m : ℝ) : Prop where
  q_box : lo ≤ q ∧ q ≤ hi
  y_box : 0.210901194287586594835391451 < y ∧ y < 0.210901194287586594835391452
  a_box : 0.037522961565497538778715660505 < a ∧ a < 0.037522961565497538778715660506
  m_box : 0.885323539526957723766169938 < m ∧ m < 0.885323539526957723766169939

theorem denominator (x : ℝ) : W x = (1+x+x^2)^2*(1-2*x-x^2) := by
  unfold W; ring

set_option maxHeartbeats 1000000 in
theorem sign_bracket : 0 < F lo ∧ F hi < 0 := by
  norm_num [lo,hi,F,W,N,P]

theorem coeff_order {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hw : 0 < W y) :
    0 < W x ∧ A x ≤ A y ∧ M x ≤ M y := by
  have hy := hx.trans_le hxy
  have h : W y ≤ W x := by unfold W; gcongr
  have hp := hw.trans_le h
  refine ⟨hp,?_,?_⟩
  · unfold A N
    gcongr
  · unfold M P
    gcongr

set_option maxHeartbeats 1200000 in
theorem coeff_bracket {q : ℝ} (hq : lo ≤ q ∧ q ≤ hi) :
    0 < W q ∧
    (0.037522961565497538778715660505 < A q ∧ A q < 0.037522961565497538778715660506) ∧
    (0.885323539526957723766169938 < M q ∧ M q < 0.885323539526957723766169939) := by
  have hl : 0 < lo := by norm_num [lo]
  obtain ⟨hp,ha,hm⟩ := coeff_order (hl.trans_le hq.1) hq.2 (by norm_num [hi,W])
  obtain ⟨_,ha',hm'⟩ := coeff_order hl hq.1 hp
  exact ⟨hp,⟨lt_of_lt_of_le (by norm_num [A,N,W,lo]) ha',
    lt_of_le_of_lt ha (by norm_num [A,N,W,hi])⟩,
    ⟨lt_of_lt_of_le (by norm_num [M,P,W,lo]) hm',
    lt_of_le_of_lt hm (by norm_num [M,P,W,hi])⟩⟩

theorem reduce_root {q : ℝ} (hw : 0 < W q) (he : F q = 0) :
    16*(1+A q/2-M q)^3 = 27*(A q)^2 := by
  unfold F at he
  unfold A M
  field_simp
  linarith only [congrArg (· * (W q)^5) he]

theorem recover_y {a m : ℝ} (ha : 0 < a) (hm : m < 1)
    (he : 16*(1+a/2-m)^3 = 27*a^2) :
    ∃ y : ℝ, 0 < y ∧ a = 4*y^3 ∧ m = B y := by
  let u := 1+a/2-m
  have hu : 0 < u := by unfold u; linarith
  change 16*u^3 = 27*a^2 at he
  let y := 3*a/(4*u)
  have h1 : u = 3*y^2 := by
    unfold y; field_simp; linarith only [he]
  have h2 : a = 4*y^3 := by
    have h3 : 4*y*u = 3*a := by unfold y; field_simp; ring
    rw [h1] at h3; linarith only [h3]
  exact ⟨y,show 0 < 3*a/(4*u) by positivity,h2,by unfold u at h1; unfold B; linarith⟩

theorem enclosed_root {q : ℝ} (hq : lo ≤ q ∧ q ≤ hi) (he : F q = 0) :
    ∃ y, Exact q y (A q) (M q) ∧ Enclosed q y (A q) (M q) := by
  obtain ⟨hw,ha,hm⟩ := coeff_bracket hq
  have h1 : 0 < A q := by linarith [ha.1]
  have h2 : M q < 1 := by linarith [hm.2]
  obtain ⟨y,hy,hA,hM⟩ := recover_y h1 h2 (reduce_root hw he)
  have h3 : 0.210901194287586594835391451 < y := by
    by_contra! hbad
    linarith only [ha.1,hA,pow_le_pow_left₀ hy.le hbad 3]
  have h4 : y < 0.210901194287586594835391452 := by
    by_contra! hbad
    linarith only [ha.2,hA,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.210901194287586594835391452) hbad 3]
  exact ⟨y,⟨lt_of_lt_of_le (by norm_num [lo]) hq.1,lt_of_le_of_lt hq.2 (by norm_num [hi]),
    hw,hy,by linarith,h1,by linarith [hm.1],h2,rfl,rfl,hA,hM⟩,
    ⟨hq,⟨h3,h4⟩,ha,hm⟩⟩

/-- No root or bound from the auxiliary Python script is assumed. -/
theorem existence : ∃ q y a m : ℝ, Exact q y a m ∧ Enclosed q y a m := by
  have hc : Continuous F := by unfold F W N P; fun_prop
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc' (by norm_num [lo,hi] : lo ≤ hi)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (F hi) (F lo) from
      ⟨sign_bracket.2.le,sign_bracket.1.le⟩)
  obtain ⟨y,hy⟩ := enclosed_root hq he
  exact ⟨q,y,A q,M q,hy⟩

end Three
