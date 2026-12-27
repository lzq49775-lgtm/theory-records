import Swing.EqualUpper

/-! The endpoint mixture is approached exclusively with finite positive
time constants. This proves sharpness for arbitrary nonlinear algorithms. -/
noncomputable section
open Set
namespace PulseThermal.Swing.Equal

variable {e u v z r : ℝ}

theorem down (he : 0 ≤ e) (hz : 0 ≤ z) : close e z ((1-e)*z) := by
  rw [close,show (1-e)*z-z = -(e*z) by ring,abs_neg,abs_of_nonneg (mul_nonneg he hz)]

theorem up (he : 0 ≤ e) (hz : 0 ≤ z) : close e z ((1+e)*z) := by
  rw [close,show (1+e)*z-z = e*z by ring,abs_of_nonneg (mul_nonneg he hz)]

set_option maxHeartbeats 1200000 in
theorem indistinguishable (he : e ∈ Icc (0:ℝ) 0.05) (hu : u ∈ Ioo (1:ℝ) 2)
    (hv : v ∈ Ioo (1:ℝ) 2) (huv : u+v=3) :
    ∃ L N x y, fits 10 20 e x y L ∧ fits 10 20 e x y N ∧ response L wave = 9*(k e)^3 ∧
      response N wave = 4*u*v := by
  obtain ⟨hk,_,hz⟩ := range he
  have hk0 : 0 < k e := zero_lt_one.trans_le hk
  have hu0 : 0 < u := zero_lt_one.trans hu.1
  have hv0 : 0 < v := zero_lt_one.trans hv.1
  obtain ⟨U,u0,u1,u2⟩ := point hu (show 0 < 3*(k e)^3*v by positivity)
  obtain ⟨V,v0,v1,v2⟩ := point hv (show 0 < 3*(k e)^3*u by positivity)
  obtain ⟨N,n0,n1,n2⟩ := point hz (show 0 < 4*u*v by positivity)
  let L := U ++ V
  have l0 : response L wave = 9*(k e)^3 := by
    rw [show L=U++V from rfl,response_append,u0,v0]
    linear_combination 3*(k e)^3*huv
  have l1 : response L (tick 10) = 6*(k e)^3*u*v := by
    rw [show L=U++V from rfl,response_append,u1,v1]
    ring
  have l2 : response L (tick 20) = 9*(k e)^3*u*v := by
    rw [show L=U++V from rfl,response_append,u2,v2]
    linear_combination 3*(k e)^3*u*v*huv
  have h := k_eq (show e < 1 by linarith [he.2])
  have ax : (1-e)*response L (tick 10) = (1+e)*response N (tick 10) := by
    rw [l1,n1]
    linear_combination 6*(k e)^2*u*v*h
  have ay : (1+e)*response L (tick 20) = (1-e)*response N (tick 20) := by
    rw [l2,n2]
    linear_combination -9*(k e)^3*u*v*h
  have nn (M : Net) (i : ℕ) : 0 ≤ response M (tick i) :=
    response_nonneg _ _ fun _ h => tick_nonneg _ h
  refine ⟨L,N,(1-e)*response L (tick 10),(1+e)*response L (tick 20),
    ⟨by rw [l0]; positivity,down he.1 (nn _ _),up he.1 (nn _ _)⟩,?_,l0,n0⟩
  rw [ax,ay]
  exact ⟨by rw [n0]; positivity,up he.1 (nn _ _),down he.1 (nn _ _)⟩

theorem lower (he : e ∈ Icc (0:ℝ) 0.05) : radius e ≤ risk 10 20 e := by
  let a := 9*(k e)^3
  let b := fun u : ℝ => 4*u*(3-u)
  let F := {u : ℝ | a-b u ≤ risk 10 20 e * (a+b u)}
  have his : Ioo (1:ℝ) 2 ⊆ F := by
    intro t ht
    obtain ⟨L,N,x,y,hL,hN,h1,h2⟩ := indistinguishable he ht
      (show 3-t ∈ Ioo (1:ℝ) 2 by constructor <;> linarith [ht.1,ht.2]) (by ring)
    have h := (div_le_iff₀ (add_pos hL.1 hN.1)).mp (risk.bound hL hN)
    rw [h1,h2] at h
    exact h
  have hF : IsClosed F := by
    apply isClosed_le
    · unfold b; fun_prop
    · unfold b; fun_prop
  have hmem : (1:ℝ) ∈ closure (Ioo (1:ℝ) 2) := by
    rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
    constructor <;> norm_num
  have h : a-b 1 ≤ risk 10 20 e * (a+b 1) := closure_minimal his hF hmem
  rw [show b 1=8 by unfold b; norm_num] at h
  have hk0 : 0 < k e := zero_lt_one.trans_le (range he).1
  exact (div_le_iff₀ (by unfold a; positivity : 0 < a + 8)).mpr h

theorem sharp (he : e ∈ Icc (0:ℝ) 0.05) :
    risk 10 20 e = (9*((1+e)/(1-e))^3-8)/(9*((1+e)/(1-e))^3+8) ∧
    safe 10 20 e (radius e) (estimator (alpha e) (beta e)) := by
  have h := (upper he).safe (signs he).2.le (signs he).1.le
  exact ⟨le_antisymm (h.bound he.1) (lower he),h⟩

theorem noiseless : risk 10 20 0 = 1/17 := by
  rw [(sharp (show (0:ℝ) ∈ Icc (0:ℝ) 0.05 by constructor <;> norm_num)).1]
  norm_num

end PulseThermal.Swing.Equal
