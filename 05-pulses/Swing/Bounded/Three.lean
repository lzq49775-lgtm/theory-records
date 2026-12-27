import Swing.Bounded.Corner

/-! An explicit design decision after three switching intervals.
The 5/32 boundary is exact, including equality. -/
noncomputable section
open Set Polynomial
open scoped Real
namespace PulseThermal.Swing.Cycle.Bounded

variable {n : ℕ} {z : Point} {d M L : ℝ}

theorem iff_design (hn : 3 ≤ n) (ho : Odd n) (hz : z ∈ triangle)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) :
    solves n d M L (radius n z d M L) (rule n z d M L) ↔ optimal n d M L z := by
  have h := odd_optimal hn ho hd hM hL
  refine ⟨?_,h.2 z⟩
  intro hr
  obtain ⟨y,hy⟩ := h.1
  have he := hr.2 _ _ (h.2 y hy).1
  have h1 := obj_pos hn hd hM hL hz
  have h2 := obj_pos hn hd hM hL hy.1
  rw [radius_eq hn rfl,radius_eq (z:=y) hn rfl,div_le_div_iff₀ (by positivity) (by positivity)] at he
  have hi : objective n d M L z ≤ objective n d M L y := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [he]
  exact ⟨hz,fun _ h' => hi.trans (hy.2 _ h')⟩

theorem classic_iff (hn : 3 ≤ n) (ho : Odd n) (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) :
    solves n d M L (radius n corner d M L) (rule n corner d M L) ↔
      M*(gain n-1) ≤ (L+2*M)*leverage n :=
  (iff_design hn ho corner_reg.1 hd hM hL).trans (ordinary hn ho hd hM hL)

theorem leverage_three : leverage 3 = 35/3 := by
  have h : Drift.inner 3 = {1,2} := by
    ext i
    simp only [Drift.inner,Finset.mem_Ioo,Finset.mem_insert,Finset.mem_singleton]
    omega
  have e1 : angle 3 1 = π/3 := by norm_num [angle]
  have e2 : angle 3 2 = π-π/3 := by norm_num [angle]; ring
  norm_num [leverage,productAt,h,classic_site,e1,e2,Real.cos_pi_sub,Real.cos_pi_div_three]

theorem gain_three : gain 3 = 99 := by
  norm_num [gain,H_step,H_zero,H_one]

theorem three_iff (hd : 0 ≤ d) (hM : 0 ≤ M) (hL : 0 < L) :
    solves 3 d M L (radius 3 corner d M L) (rule 3 corner d M L) ↔ M ≤ 5*L/32 := by
  rw [classic_iff le_rfl (by decide) hd hM hL,gain_three,leverage_three]
  constructor <;> intro h <;> linarith only [h]

theorem three_cost (d M L : ℝ) :
    radius 3 corner d M L = (L+196*d+2*M)/(99*L+196*d+2*M) := by
  rw [radius,margin,classic_height,gain_three]
  unfold corner
  dsimp
  congr 1 <;> ring

theorem three_sum (t : Fin 4 → ℝ) :
    Drift.sumUp (n:=3) (poly 3 corner) t = -18*t 0+66*t 1-80*t 2+32*t 3 := by
  rw [classic]
  norm_num [Drift.sumUp,Fin.sum_univ_succ,Drift.weight,P,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul,Polynomial.coeff_one,Polynomial.coeff_X,
    show (2:Fin 3).succ = (3:Fin 4) by decide,show (2:Fin 3).castSucc = (2:Fin 4) by decide,
    show ((2:Fin 3):ℕ) = 2 by decide]
  ring

theorem three_rule (t : Fin 4 → ℝ) (d M L : ℝ) :
    rule 3 corner d M L t =
      L*(-18*t 0 + 66*t 1 - 80*t 2 + 32*t 3 + 196*d + 2*M)/(99*L+196*d+2*M) := by
  rw [rule,three_sum,margin,classic_height,gain_three]
  unfold corner
  dsimp
  congr 1 <;> ring

end PulseThermal.Swing.Cycle.Bounded
